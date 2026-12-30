"""Regression checks for the source browser's indexing boundaries and provenance."""

import importlib.util
from html.parser import HTMLParser
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import unittest
from unittest.mock import patch
import tempfile
from urllib.parse import quote, unquote, urljoin, urlsplit
from xml.etree import ElementTree


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
TEST_OUTPUT = Path(os.environ.get("NYLL_SITE_TEST_OUTPUT", ROOT / "tmp" / "site-tests"))
SPEC = importlib.util.spec_from_file_location("build_site", ROOT / "tools" / "build_site.py")
site = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = site
SPEC.loader.exec_module(site)


class SourceIndexTests(unittest.TestCase):
    def parse(self, source):
        return site.parse_module(source, "Nyll.Example.Basic", "Nyll/Example/Basic.lean",
                                 "https://github.com/example/NYLL/blob/" + "a" * 40)

    def test_nested_comments_strings_and_quoted_syntax_do_not_create_entries(self):
        source = '''/-!
# Example

An explanation with `theorem fake`.
-/
/- theorem hidden : False := by sorry
  /- nested -/
-/
namespace Example
/-- This result is documented. -/
theorem real : True := by
  trivial
def text : String := "theorem string_fake : False := by sorry"
def raw : String := r###"theorem raw_fake : False := by sorry"###
def syntaxExample := `(command|
theorem quoted_fake : True := by trivial)
end Example
'''
        module = self.parse(source)
        self.assertEqual([d["name"] for d in module["declarations"]],
                         ["Example.real", "Example.text", "Example.raw", "Example.syntaxExample"])
        self.assertFalse(any(d["hasSorry"] for d in module["declarations"]))
        self.assertEqual(module["declarations"][0]["doc"], "This result is documented.")
        self.assertEqual(module["source"], source)

    def test_namespace_sections_escaped_names_attributes_and_root_names(self):
        source = '''namespace Outer
section Work
namespace Inner
/-- A declaration spanning lines. -/
@[simp,
  nolint unusedArguments]
private theorem «a b» (x : Nat := 4) : x = x := by
  rfl
end Inner
  theorem other : True := by trivial
end Work
def _root_.outside : Nat := 1
end Outer
'''
        declarations = self.parse(source)["declarations"]
        self.assertEqual([d["name"] for d in declarations],
                         ["Outer.Inner.«a b»", "Outer.other", "outside"])
        self.assertEqual(declarations[0]["statement"], 'theorem «a b» (x : Nat := 4) : x = x')
        self.assertIn("@[simp,", declarations[0]["source"])
        self.assertNotIn("end Inner", declarations[0]["source"])
        self.assertEqual(declarations[0]["line"], 7)
        self.assertTrue(declarations[0]["sourceUrl"].endswith("Nyll/Example/Basic.lean#L7"))

    def test_source_body_and_only_explicit_sorry_are_reported(self):
        source = '''/-- The word sorry in documentation is harmless. -/
theorem finished : True := by
  -- sorry
  trivial
/-- Work remains here. -/
theorem unfinished : False := by
  sorry
instance : Inhabited Nat := ⟨0⟩
structure Data where
  /-- A field with a default. -/
  value : Nat := 0
'''
        entries = self.parse(source)["declarations"]
        self.assertEqual([d["hasSorry"] for d in entries], [False, True, False, False])
        self.assertNotIn("Work remains", entries[0]["source"])
        self.assertNotIn("trivial", entries[0]["statement"])
        self.assertIn("trivial", entries[0]["source"])
        self.assertEqual(entries[2]["name"], "(anonymous instance)")
        self.assertIn("value : Nat := 0", entries[3]["statement"])

    def test_multiline_imports_and_unicode_names(self):
        module = self.parse('''public import Nyll.Example.Basic
import Mathlib.Data.Nat.Basic
namespace α₁
def β' : Nat := 1
end α₁
''')
        self.assertEqual(module["imports"], ["Nyll.Example.Basic", "Mathlib.Data.Nat.Basic"])
        self.assertEqual(module["declarations"][0]["name"], "α₁.β'")

    def test_section_assumptions_mutual_and_local_instances_remain_source_context(self):
        source = '''universe u
namespace A
section Arguments
variable {R : Type u} [Monoid R]
local instance (priority := low) exampleInst : Inhabited R := ⟨1⟩
theorem result (x : R) : x * 1 = x := by exact mul_one x
mutual
def odd : Nat → Bool
  | 0 => false
  | n + 1 => even n
def even : Nat → Bool
  | 0 => true
  | n + 1 => odd n
end
end Arguments
theorem outside : True := by trivial
end A
'''
        entries = self.parse(source)["declarations"]
        self.assertEqual([entry["name"] for entry in entries],
                         ["A.exampleInst", "A.result", "A.odd", "A.even", "A.outside"])
        context = "\n".join(item["source"] for item in entries[1]["context"])
        self.assertIn("variable {R : Type u} [Monoid R]", context)
        self.assertIn("local instance", context)
        outside_context = "\n".join(item["source"] for item in entries[-1]["context"])
        self.assertIn("namespace A", outside_context)
        self.assertNotIn("variable", outside_context)
        self.assertNotIn("local instance", outside_context)

    def test_malformed_input_fails_instead_of_publishing_partial_index(self):
        for source in ['/- unclosed', 'def x := "unclosed', 'def x := (3']:
            with self.subTest(source=source), self.assertRaises(site.SourceError):
                self.parse(source)

    def test_scoped_named_instance_and_anonymous_binder(self):
        module = self.parse('''namespace A
scoped instance (priority := low) inst : Inhabited Nat := ⟨0⟩
local instance (x : Nat) : Inhabited Nat := ⟨x⟩
end A
''')
        self.assertEqual([d["name"] for d in module["declarations"]],
                         ["A.inst", "(anonymous instance)"])

    def test_let_bound_result_types_never_hide_the_conclusion(self):
        for result_type in [
            "let n := 1; n = 1",
            "let n := 1; let m := n; m = n",
            "letI : Inhabited Nat := ⟨0⟩; (default : Nat) = 0",
            "let f := (fun n : Nat => n); f 1 = 1",
            "(if True then (let n := 1; n = n) else False)",
        ]:
            with self.subTest(result_type=result_type):
                header = "theorem result : " + result_type
                entry = self.parse(header + " := by sorry")["declarations"][0]
                self.assertEqual(entry["statement"], header)
                self.assertEqual(entry["source"][entry["bodyOffset"]:].strip(), "by sorry")
                self.assertFalse(entry["statementIncludesBody"])
        for result_type in [
            "have h : True := by trivial; True",
            "if True then (let n := 1; n = n) else False",
            "match 0 with | 0 => True | _ => False",
        ]:
            with self.subTest(result_type=result_type):
                declaration = "theorem result : " + result_type + " := by sorry"
                entry = self.parse(declaration)["declarations"][0]
                self.assertEqual(entry["statement"], declaration)
                self.assertTrue(entry["statementIncludesBody"])
        simple = self.parse("theorem simple : True := by\n  let n := 1\n  trivial\n")["declarations"][0]
        self.assertEqual(simple["statement"], "theorem simple : True")
        self.assertFalse(simple["statementIncludesBody"])

    def test_compound_scope_names_follow_lean_scope_components(self):
        source = '''namespace Outer
namespace A
namespace B
theorem inside : True := by trivial
end A.B
theorem outside : True := by trivial
namespace X.Y
theorem xy : True := by trivial
end Y
theorem x : True := by trivial
end X
section S.T
variable (n : Nat)
theorem inSection : n = n := by rfl
end T
theorem afterSection : True := by trivial
end S
namespace «name.with.dot»
theorem dotted : True := by trivial
end «name.with.dot»
end Outer
'''
        entries = self.parse(source)["declarations"]
        self.assertEqual([d["name"] for d in entries],
                         ["Outer.A.B.inside", "Outer.outside", "Outer.X.Y.xy", "Outer.X.x",
                          "Outer.inSection", "Outer.afterSection", "Outer.«name.with.dot».dotted"])
        self.assertNotIn("variable", "\n".join(c["source"] for c in entries[5]["context"]))

    def test_weak_namespace_and_open_in_are_scoped_to_their_command(self):
        source = '''namespace Original
section
theorem first : True := by trivial
end
with_weak_namespace _root_.Alternative
open Nat in
with_weak_namespace Nested
theorem wrapped : True := by trivial
theorem normal : True := by trivial
with_weak_namespace _root_.Other
open scoped Nat
theorem afterOpen : True := by trivial
end Original
'''
        entries = self.parse(source)["declarations"]
        self.assertEqual([d["name"] for d in entries],
                         ["Original.first", "Alternative.Nested.wrapped", "Original.normal", "Original.afterOpen"])
        wrapped_context = "\n".join(c["source"] for c in entries[1]["context"])
        self.assertIn("open Nat in", wrapped_context)
        normal_context = "\n".join(c["source"] for c in entries[2]["context"])
        self.assertNotIn("open Nat in", normal_context)

    def test_inline_command_wrappers_and_following_command_boundaries(self):
        source = '''namespace A
variable (n : Nat)
omit n in lemma first : True := by trivial
omit n in open Nat in theorem second : True := by trivial
alias aliasSecond := second
local notation3 "fortyTwo" => (42 : Nat)
scoped[A] notation "fortyThree" => (43 : Nat)
theorem third : True := by trivial
/-- info: True.intro : True -/
#guard_msgs in
#check True.intro
end A
'''
        entries = self.parse(source)["declarations"]
        self.assertEqual([d["name"] for d in entries], ["A.first", "A.second", "A.third"])
        self.assertNotIn("alias", entries[1]["source"])
        self.assertNotIn("info:", entries[2]["source"])
        self.assertIn("omit n in", "\n".join(c["source"] for c in entries[0]["context"]))
        self.assertIn("open Nat in", "\n".join(c["source"] for c in entries[1]["context"]))

    def test_deriving_clause_is_part_of_an_inductive_source(self):
        source = '''inductive Choice where
  | first
  | second
deriving DecidableEq, Repr
deriving instance Inhabited for Choice
def value : Choice := .first
'''
        entries = self.parse(source)["declarations"]
        self.assertIn("deriving DecidableEq, Repr", entries[0]["source"])
        self.assertNotIn("deriving instance", entries[0]["source"])


class SourceAttributionTests(unittest.TestCase):
    source_base = "https://github.com/example/NYLL/blob/" + "a" * 40

    def attribution(self, source, path="Nyll/Example/Basic.lean", provenance=None):
        return site.parse_module(source, path.removesuffix(".lean").replace("/", "."),
                                 path, self.source_base, provenance)["attribution"]

    def test_original_source_notices_are_preserved_without_default(self):
        header = "Copyright (c) 2026 Naganori Yamaguchi.\nAuthors: Naganori Yamaguchi (assisted by OpenAI Codex)"
        result = self.attribution("/-\n" + header + "\n-/\nmodule\ndef value := 1")
        self.assertEqual(result["notices"], [{"text": header, "line": 1}])
        self.assertIsNone(result["defaultNotice"])
        self.assertFalse(result["externalSource"])
        self.assertEqual(result["noticeLines"], header.splitlines())

    def test_headerless_original_has_documentation_only_default(self):
        result = self.attribution("import Mathlib.Data.Nat.Basic\ndef value := 1")
        self.assertIn("Original NYLL documentation:", result["defaultNotice"])
        self.assertIn("Naganori Yamaguchi", result["defaultNotice"])
        self.assertEqual(result["noticeLines"], [])
        self.assertEqual(result["notices"], [])

    def test_headerless_external_paths_never_receive_default(self):
        for path in ["Nyll/SchemeTheory/Pi1/Unknown.lean", "Pi1/Unknown.lean",
                     "Nyll/FLT/Unknown.lean", "Mathlib/Unknown.lean"]:
            with self.subTest(path=path):
                result = self.attribution("def value := 1", path)
                self.assertIsNone(result["defaultNotice"])
                self.assertTrue(result["missingNotice"])
                self.assertTrue(result["externalSource"])

    def test_manifest_mapped_external_source_without_header_is_not_reassigned(self):
        result = self.attribution("def value := 1", provenance={
            "upstream_paths": ["Pi1/FundamentalGroup/Point.lean"], "role": "nyll_extension"})
        self.assertIsNone(result["defaultNotice"])
        self.assertTrue(result["externalSource"])
        self.assertTrue(result["provenanceUrl"].endswith("/Pi1/ATTRIBUTION.md"))

    def test_headerless_pi1_provenance_and_uncertainty_remain_literal(self):
        header = "Authors: Christian Merten\nThe cited pi1 file has no copyright notice; its holder requires review."
        result = self.attribution("/-\n" + header + "\n-/\nmodule\ndef value := 1")
        self.assertEqual(result["notices"][0]["text"], header)
        self.assertIsNone(result["defaultNotice"])
        self.assertTrue(result["externalSource"])
        self.assertFalse(any("Naganori" in x for x in result["noticeLines"]))

    def test_mixed_source_keeps_scoped_blocks_and_both_credits(self):
        upstream = "Copyright (c) 2025 Christian Merten.\nAuthors: Christian Merten"
        local = "This notice applies only to NYLL proof completions, not upstream declarations.\nCopyright (c) 2026 Naganori Yamaguchi.\nAuthors: Naganori Yamaguchi (assisted by OpenAI Codex)"
        result = self.attribution(f"/-\n{upstream}\n-/\n/-\n{local}\n-/\nmodule\ndef value := 1")
        self.assertEqual([x["text"] for x in result["notices"]], [upstream, local])
        self.assertEqual(len(result["noticeLines"]), 4)
        self.assertIsNone(result["defaultNotice"])
        self.assertTrue(result["externalSource"])

    def test_flt_notice_and_attribution_links_are_not_replaced(self):
        header = "Anthropic FLT upstream notice: Copyright 2026 Anthropic, PBC.\nUpstream NOTICE: https://github.com/anthropics/fermats-last-theorem/blob/abc/NOTICE\nUpstream per-file ATTRIBUTION: https://github.com/anthropics/fermats-last-theorem/blob/abc/ATTRIBUTION.md\nLocal adaptation and maintenance: Naganori Yamaguchi."
        result = self.attribution("/-\n" + header + "\n-/\nimport Mathlib\ndef value := 1")
        self.assertEqual(result["notices"][0]["text"], header)
        self.assertEqual(result["noticeLines"], [header.splitlines()[0]])
        self.assertIsNone(result["defaultNotice"])

    def test_other_author_without_url_does_not_receive_default(self):
        result = self.attribution("-- Authors: Someone Else\n-- Licensed under Apache-2.0.\ndef value := 1")
        self.assertIsNone(result["defaultNotice"])
        self.assertEqual(result["noticeLines"], ["Authors: Someone Else"])

    def test_notices_in_leading_doc_comments_keep_their_source_scope(self):
        result = self.attribution("/-! Copyright (c) 2024 External Author.\nAdapted from an external project. -/\nmodule\ndef value := 1")
        self.assertTrue(result["externalSource"])
        self.assertIsNone(result["defaultNotice"])
        self.assertIn("External Author", result["noticeLines"][0])

    def test_original_mathlib_source_marker_without_copyright_is_not_reassigned(self):
        result = self.attribution("/- Original mathlib source:\nMathlib.Algebra.Example -/\nmodule\ndef value := 1")
        self.assertTrue(result["externalSource"])
        self.assertIsNone(result["defaultNotice"])

    def test_proof_strings_and_comments_are_not_attribution(self):
        result = self.attribution('def text := "Copyright (c) 2020 Not An Author"\n-- Authors: Also Not An Author\n')
        self.assertEqual(result["noticeLines"], [])
        self.assertEqual(result["notices"], [])
        self.assertIsNotNone(result["defaultNotice"])


class BuildTests(unittest.TestCase):
    def setUp(self):
        # Keep test fixtures separate from published output and Lean caches.
        TEST_OUTPUT.mkdir(parents=True, exist_ok=True)
        self.workspace = tempfile.TemporaryDirectory(prefix="test-", dir=TEST_OUTPUT)
        self.scratch = Path(self.workspace.name)
        self.project = self.scratch / "project"
        scope = patch.object(site, "PUBLIC_LIBRARIES", {"Example", "Odd & '量"})
        scope.start()
        self.addCleanup(scope.stop)
        (self.project / "Nyll" / "Example").mkdir(parents=True)
        (self.project / "site").mkdir()
        shutil.copyfile(ROOT / "site" / "index.html", self.project / "site" / "index.html")
        shutil.copytree(ROOT / "site" / "assets", self.project / "site" / "assets")
        (self.project / "Nyll.lean").write_text("import Nyll.Example.All\n")
        (self.project / "Nyll" / "Example" / "All.lean").write_text(
            "import Nyll.Example.Basic\n/-! # Examples\n\nA library description. -/\n")
        (self.project / "Nyll" / "Example" / "Basic.lean").write_text(
            "/-- A tiny result. -/\nnamespace Sample\ntheorem yes : True := by trivial\nend Sample\n")
        subprocess.run(["git", "init", "-q", str(self.project)], check=True)
        subprocess.run(["git", "-C", str(self.project), "add", "Nyll", "Nyll.lean", "site"], check=True)
        subprocess.run(["git", "-C", str(self.project), "-c", "user.name=NYLL tests", "-c",
                        "user.email=tests@example.invalid", "commit", "-qm", "Fixture"], check=True)

    def tearDown(self):
        resolved = self.scratch.resolve()
        self.assertTrue(resolved.is_relative_to(TEST_OUTPUT.resolve()))
        self.workspace.cleanup()

    def test_unlisted_imports_have_no_public_page_or_search_entry(self):
        hidden = self.project / "Nyll" / "Unlisted"
        hidden.mkdir()
        (hidden / "PrivateResult.lean").write_text("theorem hiddenExample : True := by trivial\n")
        public_module = self.project / "Nyll" / "Example" / "All.lean"
        public_module.write_text("import Nyll.Unlisted.PrivateResult\n" + public_module.read_text())
        output = self.scratch / "filtered-output"
        manifest = site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertEqual([row["id"] for row in manifest["libraries"]], ["Example"])
        search = (output / manifest["searchUrl"]).read_text()
        self.assertNotIn("hiddenExample", search)
        page = output / "modules/Nyll.Unlisted.PrivateResult/index.html"
        self.assertFalse(page.exists())
        self.assertNotIn("Nyll.Unlisted", (output / "sitemap-source.xml").read_text())
        visible = next(row for row in manifest["modules"] if row["name"] == "Nyll.Example.All")
        indexed = json.loads((output / visible["dataUrl"]).read_text())
        self.assertEqual(indexed["imports"], ["Nyll.Example.Basic"])
        self.assertIn("import Nyll.Unlisted.PrivateResult", indexed["source"])
        # Missing imports are still errors even when they use an omitted library's name.
        public_module.write_text("import Nyll.Unlisted.DoesNotExist\n")
        with self.assertRaisesRegex(site.SourceError, "missing local module"):
            site.build(self.project, output, "https://github.com/example/NYLL")

    def test_compressed_snapshot_preserves_statements_and_imports(self):
        import gzip
        output = self.scratch / "output"
        manifest = site.build(self.project, output, "https://github.com/example/NYLL", compress=True)
        search = json.loads(gzip.decompress((output / manifest["searchUrl"]).read_bytes()))
        self.assertEqual(len(search), manifest["counts"]["declarations"])
        row = next(m for m in manifest["modules"] if m["name"] == "Nyll.Example.Basic")
        data = json.loads(gzip.decompress((output / row["dataUrl"]).read_bytes()))
        self.assertIn("Nyll.Example.All", data["importedBy"])
        self.assertEqual(data["declarations"][0]["id"], search[0]["id"])
        self.assertEqual(data["source"], (self.project / row["path"]).read_text())

    def test_build_all_sources_graph_and_commit_links(self):
        output = self.scratch / "output"
        manifest = site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertEqual(manifest["counts"], {"libraries": 1, "modules": 3, "declarations": 1})
        self.assertEqual(manifest["libraries"][0]["doc"], "A library description.")
        module_path = next(m["dataUrl"] for m in manifest["modules"] if m["name"] == "Nyll.Example.Basic")
        module = json.loads((output / module_path).read_text())
        self.assertEqual(module["importedBy"], ["Nyll.Example.All"])
        commit = subprocess.check_output(["git", "-C", str(self.project), "rev-parse", "HEAD"], text=True).strip()
        self.assertIn("/blob/" + commit + "/", module["declarations"][0]["sourceUrl"])
        self.assertIn(commit, module_path)
        self.assertIn(commit, manifest["searchUrl"])
        self.assertTrue((output / manifest["searchUrl"]).is_file())
        home = (output / "index.html").read_text()
        self.assertIn('id="published-libraries"', home)
        main = home.split('<main id="main"', 1)[1].split('</main>', 1)[0]
        self.assertIn('href="./browse/"', main)
        self.assertNotIn('class="library-row"', main)
        self.assertNotIn('work in progress', main)
        catalog = (output / 'browse' / 'index.html').read_text()
        self.assertIn('data-page="catalog"', catalog)
        self.assertIn('href="../browse/Example/"', catalog)
        self.assertRegex(catalog, r'href="../assets/site\.css\?v=[a-f0-9]{16}"')
        self.assertIn('All source code', catalog)
        self.assertNotIn('id="sidebar"', home)
        self.assertNotIn('id="file-tree"', home)
        self.assertNotIn('id="tree-toggle"', home)
        self.assertNotIn('class="search-form"', home)
        self.assertIn('id="sidebar"', catalog)
        self.assertIn('href="../modules/Nyll/"', catalog)
        self.assertIn(f'<link rel="canonical" href="{site.SITE_URL}">', home)
        self.assertTrue((output / ".nojekyll").exists())
        sitemap = ElementTree.parse(output / "sitemap-source.xml")
        locations = [loc.text for loc in sitemap.findall(".//{http://www.sitemaps.org/schemas/sitemap/0.9}loc")]
        self.assertEqual(set(locations), {site.SITE_URL, site.SITE_URL + "browse/", site.SITE_URL + "browse/Example/",
                         *(site.SITE_URL + "modules/" + m["name"] + "/" for m in manifest["modules"])})

    def test_sitemap_uses_configured_homepage_without_inventing_query_routes(self):
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL",
                   site_url="https://example.org/libraries")
        sitemap = ElementTree.parse(output / "sitemap-source.xml")
        namespace = "{http://www.sitemaps.org/schemas/sitemap/0.9}"
        self.assertEqual(sitemap.getroot().tag, namespace + "urlset")
        locations = [loc.text for loc in sitemap.findall(".//" + namespace + "loc")]
        self.assertEqual(locations[0], "https://example.org/libraries/")
        self.assertTrue(all(url.startswith(locations[0]) and "?" not in url for url in locations))
        self.assertEqual(len(locations), 6)

    def test_sitemap_rejects_non_homepage_urls_before_writing(self):
        output = self.scratch / "output"
        for url in ["/NYLL/", "https://example.org/NYLL/?q=term", "https://example.org/#module",
                    "https://user:secret@example.org/"]:
            with self.subTest(url=url), self.assertRaisesRegex(site.SourceError, "Site URL"):
                site.build(self.project, output, "https://github.com/example/NYLL", site_url=url)
        self.assertFalse(output.exists())

    def test_missing_local_module_blocks_publishing(self):
        (self.project / "Nyll.lean").write_text("import Nyll.DoesNotExist\n")
        with self.assertRaisesRegex(site.SourceError, "missing local module"):
            site.build(self.project, self.scratch / "output", "https://github.com/example/NYLL")

    def test_rebuild_replaces_old_generated_data_but_refuses_unowned_data(self):
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL")
        stale = output / "data" / "stale.json"
        stale.write_text("old generated content")
        site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertFalse(stale.exists())
        (output / "data" / "manifest.json").unlink()
        with self.assertRaisesRegex(site.SourceError, "valid NYLL generated manifest"):
            site.build(self.project, output, "https://github.com/example/NYLL")

    def test_static_module_has_documentation_statements_assumptions_and_links_without_proofs(self):
        (self.project / "Nyll" / "Example" / "Basic.lean").write_text('''/-!
# Module guide

This module explains **identity** and $x_1 = x_1$.

- [An external reference](https://example.org/reference)
- [The source aggregate](All.lean)
- [Unsafe](javascript:alert)

<script>bad()</script>
-/
namespace Sample
variable (n : Nat)
/-- A **documented** result. -/
theorem yes : n = n := by
  -- UNIQUE_PROOF_CONTENT
  rfl
end Sample
''')
        output = self.scratch / "output"
        manifest = site.build(self.project, output, "https://github.com/example/NYLL")
        html = (output / "modules" / "Nyll.Example.Basic" / "index.html").read_text()
        self.assertIn('<strong>identity</strong>', html)
        self.assertIn('<strong>documented</strong>', html)
        self.assertIn('variable (n : Nat)', html)
        self.assertIn('theorem yes : n = n', html)
        self.assertNotIn('UNIQUE_PROOF_CONTENT', html)
        self.assertNotIn(':= by', html)
        self.assertIn('href="../../modules/Nyll.Example.All/"', html)
        self.assertIn('href="../../browse/Example/"', html)
        self.assertRegex(html, r'href="../../assets/site\.css\?v=[a-f0-9]{16}"')
        self.assertRegex(html, r'src="../../assets/site\.js\?v=[a-f0-9]{16}"')
        self.assertIn('class="brand" href="../../"', html)
        self.assertIn('action="../../"', html)
        self.assertIn('data-static-page="module" data-static-id="Nyll.Example.Basic"', html)
        self.assertIn(f'data-site-root="{site.SITE_URL}"', html)
        self.assertIn(f'<link rel="canonical" href="{site.SITE_URL}modules/Nyll.Example.Basic/">', html)
        self.assertIn('<meta property="og:url"', html)
        self.assertIn('<title>Nyll.Example.Basic · NYLL</title>', html)
        self.assertNotIn('<script>bad()</script>', html)
        self.assertIn('&lt;script&gt;bad()&lt;/script&gt;', html)
        self.assertNotIn('href="javascript:', html)
        self.assertIn('/Nyll/Example/All.lean', html)
        data_url = next(m['dataUrl'] for m in manifest['modules'] if m['name'] == 'Nyll.Example.Basic')
        entry = json.loads((output / data_url).read_text())['declarations'][0]
        self.assertIn(f'id="declaration-{entry["id"]}"', html)

    def test_all_source_pages_are_reachable_from_home_with_normal_links(self):
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL")

        class Links(HTMLParser):
            def __init__(self):
                super().__init__()
                self.links = []

            def handle_starttag(self, tag, attrs):
                if tag == 'a':
                    self.links.append(dict(attrs).get('href', ''))

        expected = {site.SITE_URL, site.SITE_URL + "browse/"}
        expected.update(site.SITE_URL + path.relative_to(output).parent.as_posix() + '/'
                        for kind in ('modules', 'browse') for path in (output / kind).glob('*/index.html'))
        seen, pending = set(), [site.SITE_URL]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            relative = unquote(urlsplit(current).path.removeprefix('/NYLL/'))
            page = output / relative / 'index.html'
            parser = Links()
            parser.feed(page.read_text())
            for href in parser.links:
                target = urljoin(current, href).split('#', 1)[0]
                if target in expected and target not in seen:
                    pending.append(target)
        self.assertEqual(seen, expected)

    def test_special_names_are_url_encoded_and_decode_to_real_page_paths(self):
        library = "Odd & '量"
        # Windows reserves "?" in file names. Keep the fragment and percent signs.
        stem = "Basic%#" if os.name == "nt" else "Basic?#"
        name = f"Nyll.{library}.{stem}"
        folder = self.project / "Nyll" / library
        folder.mkdir()
        (folder / f"{stem}.lean").write_text('def unusual : String := "<tag>"\n')
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL", site_url="https://example.org/")
        canonical = 'https://example.org/modules/' + quote(name, safe='') + '/'
        module_page = output / unquote(urlsplit(canonical).path.lstrip('/')) / 'index.html'
        self.assertTrue(module_page.is_file())
        html = module_page.read_text()
        self.assertIn(f'<link rel="canonical" href="{canonical}">', html)
        self.assertIn('Nyll.Odd &amp; &#x27;量.' + stem, html)
        catalog = (output / 'browse/index.html').read_text()
        self.assertIn('../browse/' + quote(library, safe='') + '/', catalog)
        namespace = '{http://www.sitemaps.org/schemas/sitemap/0.9}'
        locations = [element.text for element in ElementTree.parse(output / 'sitemap-source.xml').findall('.//' + namespace + 'loc')]
        self.assertIn(canonical, locations)
        self.assertTrue(all(not urlsplit(url).query and not urlsplit(url).fragment for url in locations))

    def test_stale_pages_cleanup_preserves_unrelated_outputs(self):
        extra = self.project / "Nyll" / "Example" / "Removed.lean"
        extra.write_text('theorem gone : True := by trivial\n')
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL")
        stale = output / 'modules' / 'Nyll.Example.Removed' / 'index.html'
        unrelated = stale.parent / 'notes.txt'
        unrelated.write_text('Keep this output')
        other = output / 'modules' / 'unrelated'
        other.mkdir()
        (other / 'index.html').write_text('Not a generated source page')
        extra.unlink()
        site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertFalse(stale.exists())
        self.assertEqual(unrelated.read_text(), 'Keep this output')
        self.assertEqual((other / 'index.html').read_text(), 'Not a generated source page')

    def test_modified_or_redirected_source_pages_are_not_deleted_or_overwritten(self):
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL")
        target = output / 'modules' / 'Nyll.Example.Basic' / 'index.html'
        target.write_text('User content')
        with self.assertRaisesRegex(site.SourceError, 'unrelated or modified source page'):
            site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertEqual(target.read_text(), 'User content')
        target.unlink()
        outside = self.scratch / 'unrelated.html'
        outside.write_text('Outside output')
        target.symlink_to(outside)
        with self.assertRaisesRegex(site.SourceError, 'redirected generated source page'):
            site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertEqual(outside.read_text(), 'Outside output')

    def test_inventory_cannot_delete_paths_outside_generated_route_trees(self):
        output = self.scratch / "output"
        site.build(self.project, output, "https://github.com/example/NYLL")
        unrelated = output / 'keep.html'
        unrelated.write_text('Keep')
        inventory = output / '.source-pages.json'
        data = json.loads(inventory.read_text())
        data['pages']['keep.html'] = 'invalid'
        inventory.write_text(json.dumps(data))
        with self.assertRaisesRegex(site.SourceError, 'inventory path'):
            site.build(self.project, output, "https://github.com/example/NYLL")
        self.assertEqual(unrelated.read_text(), 'Keep')


if __name__ == "__main__":
    unittest.main()
