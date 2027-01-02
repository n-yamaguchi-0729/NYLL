"""Checks for mathematical guide provenance, review gates, and static navigation.

Copyright (c) 2026 Naganori Yamaguchi. Apache-2.0.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
"""
import copy
from contextlib import contextmanager
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree as ET

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
import build_guides as guides


def fixture():
    return {
        "slug": "pro-c-groups", "repository": "ProCGroups", "title": "Pro-C Groups",
        "summary": "An example.", "overview": ["Finite quotients."], "scopeNote": "Selected results.",
        "references": [{"id": "example", "type": "book", "author": "A. Author", "title": "Groups",
                        "year": "2026", "url": "https://example.org/groups"}],
        "entries": [{"slug": "example", "title": "A result", "kind": "theorem", "summary": "Reflexivity.",
                     "statement": [r"For $n\in\mathbb N$, $$n=n.$$"], "discussion": ["An example."],
                     "history": ["Context."], "references": ["example"],
                     "lean": [{"path": "Nyll/Example.lean", "name": "Example.result"}]}],
    }


def parsed(source):
    return guides.parse_module(source, "Nyll.Example", "Nyll/Example.lean", "https://example.org/blob/" + "a" * 40)


def published_files():
    return {
        "Nyll/Example.lean": b"import Nyll.Dependency\nnamespace Example\ntheorem result : True := by trivial\nend Example\n",
        "Nyll/Dependency.lean": b"import Nyll.Leaf\nimport Mathlib.Data.Nat.Basic\ndef helper : Nat := 1\n",
        "Nyll/Leaf.lean": b"/- import Nyll.CommentOnly -/\ndef leaf : Nat := 2\n",
        "Nyll/Unrelated.lean": b"def unrelated : Nat := 3\n",
        "lake-manifest.json": b'{"packages":[{"name":"mathlib","rev":"old"}]}\n',
        "lean-toolchain": b"leanprover/lean4:v4.35.0-rc2\n",
    }


def publication(files):
    return {"source_commit": "b" * 40, "canonical_repository": "n-yamaguchi-0729/NYLL",
            "repository": "n-yamaguchi-0729/ProCGroups",
            "source_hashes": {name: hashlib.sha256(blob).hexdigest() for name, blob in files.items()}}


@contextmanager
def guide_site():
    """An isolated published-source fixture; no Git or Lean process is run."""
    parent = Path(os.environ.get("NYLL_SITE_TEST_OUTPUT", ROOT / "tmp" / "site-tests"))
    parent.mkdir(parents=True, exist_ok=True)
    files = published_files()
    with tempfile.TemporaryDirectory(dir=parent) as temporary:
        root = Path(temporary)
        editorial = root / "site/guides"
        editorial.mkdir(parents=True)
        (editorial / "pro-c-groups.json").write_text(json.dumps(fixture()), encoding="utf-8")
        with patch.dict(guides.REPOSITORIES, {"pro-c-groups": "ProCGroups"}, clear=True), \
                patch.object(guides, "git", return_value="a" * 40), \
                patch.object(guides, "source_text", side_effect=lambda *_: json.dumps(publication(files))), \
                patch.object(guides, "source_blobs", side_effect=lambda _p, _s, names: {p: files[p] for p in names}):
            yield root, editorial


def output_bytes(output):
    return {path.relative_to(output): path.read_bytes() for path in output.rglob("*") if path.is_file()}


class GuideTests(unittest.TestCase):
    def test_generalized_jacobian_repository_rename_preserves_routes_and_modules(self):
        guide = json.loads((ROOT / "site/guides/jacobian-varieties.json").read_text(encoding="utf-8"))
        guides.validate_guide(guide)
        self.assertEqual(guide["repository"], "GeneralizedJacobianVarieties")
        self.assertEqual(guide["slug"], "jacobian-varieties")
        paths = [target["path"] for entry in guide["entries"] for target in entry["lean"]]
        self.assertTrue(any(path.startswith("Nyll/JacobianVarieties/") for path in paths))
        self.assertTrue(all((ROOT / path).is_file() for path in paths))
        self.assertFalse(any("GeneralizedJacobianVarieties" in path for path in paths))
        rendered = guides.overview_page(guide, [], guides.SITE_URL)
        self.assertIn('href="https://github.com/n-yamaguchi-0729/GeneralizedJacobianVarieties"', rendered)
        self.assertIn("GeneralizedJacobianVarieties on GitHub", rendered)
        self.assertNotIn("github.com/n-yamaguchi-0729/JacobianVarieties", rendered)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("https://github.com/n-yamaguchi-0729/GeneralizedJacobianVarieties", readme)
        self.assertNotIn("github.com/n-yamaguchi-0729/JacobianVarieties", readme)

    def test_private_distribution_is_excluded_from_public_guides_and_review_lock(self):
        retired = "etale-fundamental-groups-and-cohomology"
        self.assertNotIn(retired, guides.REPOSITORIES)
        self.assertNotIn("EtaleFundamentalGroupsAndCohomology", guides.REPOSITORIES.values())
        lock = json.loads((ROOT / "site/guides/review-lock.json").read_text(encoding="utf-8"))
        with_excerpts = {g["slug"] for g in guides.load_guides(ROOT / "site/guides")
                         if any("lean" in entry for entry in g["entries"])}
        self.assertEqual(lock["schemaVersion"], 3)
        self.assertEqual(set(lock["dependencyHashes"]), with_excerpts)
        self.assertFalse(any(key.startswith(retired + "/") for key in lock["fingerprints"]))
        self.assertTrue(all(key.split("/", 1)[0] in guides.REPOSITORIES
                            for key in lock["fingerprints"]))

    def test_integrated_results_are_addressable_and_have_public_references(self):
        index = guides.load_guides(ROOT / "site/guides")
        self.assertEqual(len(index), 9)
        routes = set()
        for guide in index:
            guides.validate_guide(guide)
            for entry in guide["entries"]:
                route = (guide["slug"], entry["slug"])
                self.assertNotIn(route, routes)
                routes.add(route)
                self.assertTrue(entry["references"])
                for source in entry["lean"]:
                    self.assertTrue((ROOT / source["path"]).is_file(), source["path"])
        self.assertIn(("etale-cohomology", "hard-lefschetz"), routes)
        self.assertIn(("etale-homotopy", "friedlander-whitehead"), routes)
        self.assertIn(("nyll", "deligne-mumford"), routes)
        self.assertIn(("jacobian-varieties", "albanese-factorization"), routes)

    def test_theorem_pages_and_work_level_bibliographies(self):
        for guide in guides.load_guides(ROOT / "site/guides"):
            overview = guides.overview_page(guide, guide["entries"], guides.SITE_URL)
            used = {ref for entry in guide["entries"] for ref in entry["references"]}
            self.assertEqual(overview.count('<li id="ref-'), len(used), guide["slug"])
            if guide["slug"] == "etale-homotopy":
                self.assertEqual(overview.count('href="https://doi.org/10.1515/9781400881499"'), 1)
                self.assertIn('<cite>Étale Homotopy of Simplicial Schemes</cite>', overview)
                self.assertNotIn("Proposition 4.5", overview)
            for entry in guide["entries"]:
                with self.subTest(library=guide["slug"], result=entry["slug"]):
                    rendered = guides.entry_page(guide, {**entry, "selected": []}, None, guides.SITE_URL)
                    self.assertNotIn('class="references"', rendered)
                    self.assertNotIn('id="references"', rendered)
                    self.assertNotIn('<h2>References</h2>', rendered)
                    self.assertNotIn('<h2>Hypotheses</h2>', rendered)
                    if entry["kind"] == "theorem":
                        self.assertIn('<p class="lead">', rendered)
                        self.assertEqual(rendered.count('<h2>Mathematical statement</h2>'), 1)
                        self.assertRegex(rendered.split('id="statement"', 1)[1], r'\$\$[^$]+\$\$')

    def test_repeated_works_are_rejected_even_with_different_locators(self):
        for change in ({"title": "Other", "url": "https://example.org/groups#page=10"},
                       {"title": " GROUPS ", "url": "https://example.org/second-link"}):
            data = fixture()
            data["references"].append({**data["references"][0], "id": "second", **change})
            with self.assertRaisesRegex(guides.SourceError, "Repeated work"):
                guides.validate_guide(data)

    def test_home_catalog_includes_nyll_and_a_browse_action(self):
        html = (ROOT / "site/index.html").read_text(encoding="utf-8")
        catalog = html.split('<ul class="published-list">', 1)[1].split('</ul>', 1)[0]
        for slug in guides.REPOSITORIES:
            self.assertEqual(catalog.count(f'href="./libraries/{slug}/"'), 1)
        self.assertNotIn('The full collection also covers', html)
        self.assertIn('href="./browse/" class="all-sources"', html)

    def test_local_snapshot_checks_imports_and_anchor_without_fetching(self):
        import gzip
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            revision = "a" * 40
            output = root / "_site"
            editorial = root / "site/guides"
            editorial.mkdir(parents=True)
            (editorial / "pro-c-groups.json").write_text(json.dumps(fixture()))
            files = published_files()
            files["lakefile.toml"] = b'name = "Nyll"'
            rows = []
            def index(name, data):
                module = name.replace("/", ".").removesuffix(".lean")
                parsed = guides.parse_module(data.decode(), module, name, f"{guides.NYLL}/blob/{revision}")
                path = f"data/{revision}/modules/{module}.json.gzip"
                (output / path).parent.mkdir(parents=True, exist_ok=True)
                (output / path).write_bytes(gzip.compress(json.dumps(parsed).encode()))
                return {"name": module, "dataUrl": path}
            for name, data in files.items():
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_bytes(data)
                if name.endswith(".lean"):
                    rows.append(index(name, data))
            (output / "data/manifest.json").write_text(json.dumps({
                "source": {"repo": guides.NYLL, "commit": revision}, "modules": rows}))
            with patch.dict(guides.REPOSITORIES, {"pro-c-groups": "ProCGroups"}, clear=True), \
                 patch.object(guides, "git", return_value=revision):
                guides.build(root, output, write_lock=True)
                guides.build(root, output)
                result = (output / "libraries/pro-c-groups/example/index.html").read_text(encoding="utf-8")
                self.assertIn("/modules/Nyll.Example/#declaration-", result)
                self.assertIn(guides.NYLL + "/blob/" + revision, result)
                before = output_bytes(output)
                new_leaf = b"def leaf : Nat := 3"
                (root / "Nyll/Leaf.lean").write_bytes(new_leaf)
                with self.assertRaisesRegex(guides.SourceError, "Source changed"):
                    guides.build(root, output)
                self.assertEqual(output_bytes(output), before)
                index("Nyll/Leaf.lean", new_leaf)
                with self.assertRaisesRegex(guides.SourceError, "review required"):
                    guides.build(root, output)

    def test_declaration_diagnostic_distinguishes_context_from_proof_changes(self):
        # The separate dependency lock deliberately guards the whole file too.
        first = parsed("namespace Example\nvariable (n : Nat)\ntheorem result : n = n := by rfl\nend Example\n")
        proof = parsed("namespace Example\nvariable (n : Nat)\ntheorem result : n = n := by\n  simp\nend Example\n")
        hypothesis = parsed("namespace Example\nvariable (n : Int)\ntheorem result : n = n := by rfl\nend Example\n")
        fp = lambda m: guides.declaration_fingerprint(m["declarations"][0], m["imports"])
        self.assertEqual(fp(first), fp(proof))
        self.assertNotEqual(fp(first), fp(hypothesis))
        self.assertNotEqual(fp(first), guides.declaration_fingerprint(first["declarations"][0], ["Mathlib"]))

    def test_definition_body_changes_require_review(self):
        first = parsed("def value : Nat := 2\n")["declarations"][0]
        second = parsed("def value : Nat := 3\n")["declarations"][0]
        self.assertNotEqual(guides.declaration_fingerprint(first, []), guides.declaration_fingerprint(second, []))

    def test_math_and_raw_html_are_preserved_as_text(self):
        rendered = guides.inline(r"$x_1 < x_2$ <script>alert(1)</script> **text** `code`")
        self.assertIn("$x_1 &lt; x_2$", rendered)
        self.assertNotIn("<script>", rendered)
        self.assertIn("<strong>text</strong>", rendered)
        with self.assertRaises(guides.SourceError):
            guides.safe_url("javascript:alert(1)")

    def test_source_block_preserves_and_escapes_original_notices(self):
        module = parsed("/- Copyright (c) 2025 A. Author.\nAuthors: A. Author <script>\nApache-2.0. -/\n"
                        "theorem result : True := by trivial\n")
        block = guides.source_block({"declaration": module["declarations"][0], "module": module,
                                     "nyllUrl": "https://example.org/source"}, "theorem")
        self.assertIn("Source credits and license", block)
        self.assertIn("Copyright (c) 2025 A. Author.", block)
        self.assertIn("Authors: A. Author &lt;script&gt;", block)
        self.assertNotIn("<script>", block)

    def test_definition_content_is_visible_without_opening_proof_details(self):
        module = parsed("namespace Example\nvariable (n : Nat)\n"
                        "def Faithful : Prop := ∀ m : Nat, n + m = m + n\n"
                        "theorem faithful : Faithful n := by intro m; omega\nend Example\n")
        definition, theorem = module["declarations"]
        block = guides.source_block({"declaration": definition, "module": module,
                                     "nyllUrl": "https://example.org/source"}, "definition")
        self.assertIn("∀ m : Nat, n + m = m + n", block.split("<details>")[0])
        self.assertNotIn("Full declaration and proof", block)
        proof_block = guides.source_block({"declaration": theorem, "module": module,
                                           "nyllUrl": "https://example.org/source"}, "theorem")
        self.assertIn("theorem faithful : Faithful n", proof_block.split("<details>")[0])
        self.assertNotIn("omega", proof_block.split("<details>")[0])
        self.assertIn("omega", proof_block)

    def test_equivalence_construction_and_let_bound_proof_only_appear_in_details(self):
        module = parsed("/-- Example. -/\nnoncomputable def equivalence : Nat ≃ Nat := Equiv.refl _\n"
                        "theorem result :\n  let n := (1 : Nat)\n  n = 1 := by rfl\n")
        for decl, last_line, label, body in zip(module["declarations"],
                ["Nat ≃ Nat", "n = 1"], ["Construction", "Proof"], ["Equiv.refl _", "by rfl"]):
            block = guides.source_block({"declaration": decl, "module": module, "nyllUrl": "#"}, "theorem")
            self.assertIn(last_line + "</code></pre><details><summary>" + label, block)
            self.assertEqual(block.count(body), 1)
            self.assertEqual(block.count(decl["statement"]), 1)
            self.assertIn(f'<summary>{label}</summary><pre><code class="language-lean">{body}</code>', block)

    def test_unresolved_proof_boundary_cannot_be_published_as_a_statement(self):
        module = parsed("theorem result : match 0 with | _ => True := by trivial\n")
        with self.assertRaisesRegex(guides.SourceError, "Cannot separate.*result"):
            guides.source_block({"declaration": module["declarations"][0], "module": module,
                                 "nyllUrl": "#"}, "theorem")

    def test_invalid_targets_and_missing_references_are_rejected(self):
        data = fixture()
        guides.validate_guide(data)
        data["entries"][0]["lean"][0]["path"] = "Nyll/../../secrets.lean"
        with self.assertRaises(guides.SourceError):
            guides.validate_guide(data)
        data = fixture()
        data["entries"][0]["references"] = ["missing"]
        with self.assertRaises(guides.SourceError):
            guides.validate_guide(data)
        data = fixture()
        data["entries"][0]["lean"][0]["show"] = "yes"
        with self.assertRaises(guides.SourceError):
            guides.validate_guide(data)

    def test_named_condition_is_shown_and_other_related_sources_remain_links(self):
        data = fixture()
        module = parsed("namespace Example\n"
                        "theorem result : Faithful := by exact witness\n"
                        "def Faithful : Prop := ∀ n : Nat, n = n\n"
                        "theorem related : True := by trivial\nend Example\n")
        selected = [{"declaration": d, "module": module, "nyllUrl": "https://example.org/source",
                     "show": d["name"] == "Example.Faithful"} for d in module["declarations"]]
        entry = {**data["entries"][0], "selected": selected}
        rendered = guides.entry_page(data, entry, {"revision": "a" * 40}, "https://example.org/")
        self.assertNotIn('<h2>References</h2>', rendered)
        self.assertNotIn('id="references"', rendered)
        self.assertNotIn('https://example.org/groups', rendered)
        self.assertIn('<h2>Mathematical statement</h2>', rendered)
        self.assertNotIn('<h2>Hypotheses</h2>', rendered)
        overview = guides.overview_page(data, [entry], "https://example.org/")
        self.assertIn("References used in these guides", overview)
        self.assertIn("https://example.org/groups", overview)
        self.assertEqual(rendered.count('<article class="lean-source">'), 2)
        self.assertIn("∀ n : Nat, n = n", rendered)
        related = rendered.split('<details class="related-sources">')[1].split('</details>')[0]
        self.assertIn("Example.related", related)
        self.assertNotIn("Example.Faithful", related)

    def test_extract_checks_published_hash_and_missing_or_unfinished_declaration(self):
        source = "namespace Example\ntheorem result : True := by trivial\nend Example\n"
        def run(text, name="Example.result", correct_hash=True):
            data = fixture()
            data["entries"][0]["lean"][0]["name"] = name
            files = published_files()
            files["Nyll/Example.lean"] = text.encode()
            manifest = publication(files)
            if not correct_hash:
                manifest["source_hashes"]["Nyll/Example.lean"] = "0" * 64
            def read(_path, _sha, names):
                return {path: files[path] for path in names}
            with patch.object(guides, "git", return_value="a" * 40), \
                    patch.object(guides, "source_text", return_value=json.dumps(manifest)), \
                    patch.object(guides, "source_blobs", side_effect=read):
                return guides.extract(data, Path("unused"), False)
        entries, _ = run(source)
        self.assertIn("/blob/" + "b" * 40, entries[0]["selected"][0]["nyllUrl"])
        with self.assertRaises(guides.SourceError):
            run(source, "Missing")
        with self.assertRaises(guides.SourceError):
            run(source.replace("trivial", "sorry"))
        with self.assertRaises(guides.SourceError):
            run(source, correct_hash=False)

    def test_header_reads_comments_modifiers_and_multiline_imports_only(self):
        source = """/- license /- nested import Nyll.Fake -/ -/
module
prelude
public /- split -/ meta import
  Nyll.First
meta import all Nyll.Second -- trailing import Nyll.Fake
import Mathlib.Data.Nat.Basic
/-! Documentation mentioning import Nyll.Fake. -/
@[expose] public section
def body := "unterminated string ignored by the header reader
"""
        self.assertEqual(guides.header_imports(source, "test.lean"),
                         ["Nyll.First", "Nyll.Second", "Mathlib.Data.Nat.Basic"])
        self.assertEqual(guides.header_imports("import Nyll.A import Nyll.B\nnamespace X\n", "test.lean"),
                         ["Nyll.A", "Nyll.B"])
        self.assertEqual(guides.header_imports("-- import Nyll.Fake", "test.lean"), [])
        self.assertEqual(guides.header_imports("\ufeffprelude\nimport Init\n", "test.lean"), ["Init"])

    def test_header_rejects_unsupported_or_malformed_imports(self):
        bad_headers = [
            "import", "import\nnamespace X", "import Nyll.A Nyll.B", "import Nyll.A.",
            "import Nyll.Δ", "import Nyll.«A.B»", 'import "Nyll.A"',
            "private import Nyll.A", "public import Nyll.A", "meta import Nyll.A",
            "import all Nyll.A", "module\npublic import all Nyll.A",
            "module\nmeta public import Nyll.A", "import Nyll.A\nprelude",
            "module\nmodule\nimport Nyll.A", "/- unfinished", "new_header_form Nyll.A",
        ]
        for source in bad_headers:
            with self.subTest(source=source), self.assertRaisesRegex(guides.SourceError, "Lean header"):
                guides.header_imports(source, "test.lean")

    def test_git_batch_reads_exact_bytes_and_rejects_missing_or_truncated_blobs(self):
        names, blobs = ["Nyll/A.lean", "lean-toolchain"], ["-- α\r\n".encode(), b"lean\n"]
        response = b"".join(b"a" * 40 + b" blob " + str(len(blob)).encode() + b"\n" + blob + b"\n"
                            for blob in blobs)
        with patch.object(guides.subprocess, "check_output", return_value=response) as read:
            self.assertEqual(guides.source_blobs(Path("repo"), "a" * 40, names), dict(zip(names, blobs)))
            self.assertEqual(read.call_count, 1)
            self.assertEqual(read.call_args.kwargs["input"],
                             b"".join(("a" * 40 + ":" + path + "\n").encode() for path in names))
        for bad in [b"a:Nyll/A.lean missing\n", b"a tree 2\nab\n", b"a blob 5\nab\n", response + b"extra"]:
            with self.subTest(response=bad), patch.object(guides.subprocess, "check_output", return_value=bad), \
                    self.assertRaises(guides.SourceError):
                guides.source_blobs(Path("repo"), "a" * 40, names)

    def test_dependency_closure_excludes_unrelated_files_and_never_parses_bodies(self):
        files = published_files()
        # A cyclic import in this isolated fixture must not cause repeated reads.
        files["Nyll/Leaf.lean"] = b"import Nyll.Dependency\ndef leaf := \"not scanned\n"
        reads = []
        def read(_path, _sha, names):
            reads.extend(names)
            return {path: files[path] for path in names}
        with patch.object(guides, "source_blobs", side_effect=read), \
                patch.object(guides, "parse_module", side_effect=AssertionError("must not parse bodies")):
            sources, hashes = guides.dependency_sources(Path("ProCGroups"), "a" * 40,
                                                       publication(files), {"Nyll/Example.lean"})
        expected = set(files) - {"Nyll/Unrelated.lean"}
        self.assertEqual(set(hashes), expected)
        self.assertEqual(set(reads), expected)
        self.assertEqual(len(reads), len(expected))
        self.assertEqual(set(sources), {"Nyll/Example.lean"})

    def test_dependency_and_configuration_blobs_are_verified_against_publication(self):
        files = published_files()
        for bad_path in ["Nyll/Dependency.lean", "Nyll/Leaf.lean", *guides.DEPENDENCY_CONFIG]:
            for missing in [False, True]:
                manifest = publication(files)
                if missing:
                    del manifest["source_hashes"][bad_path]
                else:
                    manifest["source_hashes"][bad_path] = "0" * 64
                with self.subTest(path=bad_path, missing=missing), \
                        patch.object(guides, "source_blobs", side_effect=lambda _p, _s, names: {p: files[p] for p in names}), \
                        self.assertRaisesRegex(guides.SourceError, "publication source hash|Publication source hash"):
                    guides.dependency_sources(Path("ProCGroups"), "a" * 40, manifest, {"Nyll/Example.lean"})

    def test_build_guard_blocks_changed_dependencies_but_allows_unrelated_updates(self):
        parent = Path(os.environ.get("NYLL_SITE_TEST_OUTPUT", ROOT / "tmp" / "site-tests"))
        parent.mkdir(parents=True, exist_ok=True)
        files = published_files()
        with tempfile.TemporaryDirectory(dir=parent) as temporary:
            root = Path(temporary)
            editorial = root / "site/guides"
            editorial.mkdir(parents=True)
            (editorial / "pro-c-groups.json").write_text(json.dumps(fixture()), encoding="utf-8")
            with patch.dict(guides.REPOSITORIES, {"pro-c-groups": "ProCGroups"}, clear=True), \
                    patch.object(guides, "git", return_value="a" * 40), \
                    patch.object(guides, "source_text", side_effect=lambda *_: json.dumps(publication(files))), \
                    patch.object(guides, "source_blobs", side_effect=lambda _p, _s, names: {p: files[p] for p in names}):
                guides.build(root, root / "output", root / "sources", write_lock=True)
                lock = json.loads((editorial / "review-lock.json").read_text(encoding="utf-8"))
                self.assertEqual(lock["schemaVersion"], 2)
                self.assertNotIn("Nyll/Unrelated.lean", lock["dependencyHashes"]["pro-c-groups"])
                # Even a proof-only change is guarded, as are transitive helpers
                # and the pinned Mathlib/Lean environment.
                changes = {
                    "Nyll/Example.lean": files["Nyll/Example.lean"].replace(b"by trivial", b"by exact True.intro"),
                    "Nyll/Dependency.lean": files["Nyll/Dependency.lean"].replace(b":= 1", b":= 5"),
                    "Nyll/Leaf.lean": files["Nyll/Leaf.lean"].replace(b":= 2", b":= 4"),
                    "lake-manifest.json": files["lake-manifest.json"].replace(b"old", b"new"),
                    "lean-toolchain": b"leanprover/lean4:v4.36.0\n",
                }
                for path, changed in changes.items():
                    original, files[path] = files[path], changed
                    with self.subTest(path=path), self.assertRaisesRegex(guides.SourceError, "review required"):
                        guides.build(root, root / "failed-output", root / "sources")
                    self.assertFalse((root / "failed-output").exists())
                    files[path] = original
                files["Nyll/Unrelated.lean"] = b"def unrelated : Nat := 99\n"
                guides.build(root, root / "output", root / "sources")
                lock["schemaVersion"] = 1
                del lock["dependencyHashes"]
                (editorial / "review-lock.json").write_text(json.dumps(lock), encoding="utf-8")
                with self.assertRaisesRegex(guides.SourceError, "missing or outdated"):
                    guides.build(root, root / "failed-output", root / "sources")
                self.assertFalse((root / "failed-output").exists())

    def test_rerun_removes_retired_entries_preserves_unmanaged_files_and_guards_review(self):
        with guide_site() as (root, editorial):
            data = fixture()
            for slug in ("retired", "retired-with-notes"):
                data["entries"].append({**copy.deepcopy(data["entries"][0]), "slug": slug})
            guide_json = editorial / "pro-c-groups.json"
            guide_json.write_text(json.dumps(data), encoding="utf-8")
            output = root / "output"
            guides.build(root, output, root / "sources", write_lock=True)
            library = output / "libraries/pro-c-groups"
            notes = library / "retired-with-notes/notes.txt"
            notes.write_text("Keep these notes.", encoding="utf-8")
            unrelated = library / "manual/index.html"
            unrelated.parent.mkdir()
            unrelated.write_text("Handwritten page.", encoding="utf-8")
            data["entries"] = data["entries"][:1]
            guide_json.write_text(json.dumps(data), encoding="utf-8")
            before = output_bytes(output)
            lock_before = (editorial / "review-lock.json").read_bytes()
            with self.assertRaisesRegex(guides.SourceError, "review required"):
                guides.build(root, output, root / "sources")
            self.assertEqual(output_bytes(output), before)
            self.assertEqual((editorial / "review-lock.json").read_bytes(), lock_before)

            guides.build(root, output, root / "sources", write_lock=True)
            self.assertFalse((library / "retired").exists())
            self.assertFalse((notes.parent / "index.html").exists())
            self.assertEqual(notes.read_text(encoding="utf-8"), "Keep these notes.")
            self.assertEqual(unrelated.read_text(encoding="utf-8"), "Handwritten page.")
            self.assertTrue((library / "example/index.html").is_file())
            self.assertIn("<h2>Selected results</h2>", (library / "index.html").read_text(encoding="utf-8"))
            locations = ET.parse(output / "sitemap-guides.xml").findall(".//{" + guides.NAMESPACE + "}loc")
            self.assertEqual({loc.text for loc in locations}, {
                guides.SITE_URL + "libraries/pro-c-groups/",
                guides.SITE_URL + "libraries/pro-c-groups/example/",
            })

    def test_unsafe_previous_sitemap_paths_fail_before_mutation(self):
        bad_urls = [
            guides.SITE_URL + "libraries/pro-c-groups/../victim/",
            guides.SITE_URL + "libraries/pro-c-groups/%2e%2e/victim/",
            guides.SITE_URL + "libraries/pro-c-groups/example/?download=1",
            "https://other.example/libraries/pro-c-groups/example/",
        ]
        for url in bad_urls:
            with self.subTest(url=url), guide_site() as (root, editorial):
                output = root / "output"
                guides.build(root, output, root / "sources", write_lock=True)
                sitemap = output / "sitemap-guides.xml"
                tree = ET.parse(sitemap)
                tree.findall(".//{" + guides.NAMESPACE + "}loc")[-1].text = url
                tree.write(sitemap, encoding="utf-8", xml_declaration=True)
                before = output_bytes(output)
                lock_before = (editorial / "review-lock.json").read_bytes()
                with self.assertRaisesRegex(guides.SourceError, "sitemap"):
                    guides.build(root, output, root / "sources", write_lock=True)
                self.assertEqual(output_bytes(output), before)
                self.assertEqual((editorial / "review-lock.json").read_bytes(), lock_before)

    def test_symlinks_in_current_retired_and_output_paths_are_rejected(self):
        for kind in ("retired-file", "retired-directory", "current-file", "output"):
            with self.subTest(kind=kind), guide_site() as (root, editorial):
                output = root / "output"
                guides.build(root, output, root / "sources", write_lock=True)
                page = output / "libraries/pro-c-groups/example/index.html"
                outside = root / "outside"
                outside.mkdir()
                external_page = outside / "index.html"
                external_page.write_text("Unmanaged content.", encoding="utf-8")
                if kind == "output":
                    link = root / "linked-output"
                    link.symlink_to(output, target_is_directory=True)
                    build_output = link
                else:
                    page.unlink()
                    if kind == "retired-directory":
                        page.parent.rmdir()
                        page.parent.symlink_to(outside, target_is_directory=True)
                    else:
                        page.symlink_to(external_page)
                    build_output = output
                    if kind.startswith("retired"):
                        data = fixture()
                        data["entries"] = []
                        (editorial / "pro-c-groups.json").write_text(json.dumps(data), encoding="utf-8")
                before = output_bytes(output)
                lock_before = (editorial / "review-lock.json").read_bytes()
                with self.assertRaisesRegex(guides.SourceError, "Symlink"):
                    guides.build(root, build_output, root / "sources", write_lock=True)
                self.assertEqual(output_bytes(output), before)
                self.assertEqual(external_page.read_text(encoding="utf-8"), "Unmanaged content.")
                self.assertEqual((editorial / "review-lock.json").read_bytes(), lock_before)

    def test_static_pages_sitemap_and_review_failure_before_writing(self):
        parent = Path(os.environ.get("NYLL_SITE_TEST_OUTPUT", ROOT / "tmp" / "site-tests"))
        parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=parent) as temporary:
            root = Path(temporary)
            editorial = root / "site/guides"
            editorial.mkdir(parents=True)
            data = fixture()
            (editorial / "pro-c-groups.json").write_text(json.dumps(data), encoding="utf-8")
            module = parsed("namespace Example\nvariable (n : Nat)\ntheorem result : n = n := by rfl\nend Example\n")
            selected = {"declaration": module["declarations"][0], "module": module, "nyllUrl": "https://example.org/source"}
            entries = [{**data["entries"][0], "selected": [selected]}]
            snapshot = {"repository": "ProCGroups", "revision": "a" * 40, "nyllRevision": "b" * 40,
                        "fingerprints": {"pro-c-groups/example/Example.result": "reviewed"},
                        "dependencyHashes": {"Nyll/Example.lean": "c" * 64}}
            with patch.dict(guides.REPOSITORIES, {"pro-c-groups": "ProCGroups"}, clear=True), patch.object(guides, "extract", return_value=(entries, snapshot)):
                guides.build(root, root / "output", root / "sources", write_lock=True)
                result = root / "output/libraries/pro-c-groups/example/index.html"
                html = result.read_text(encoding="utf-8")
                self.assertIn('href="../"', html)
                self.assertIn("variable (n : Nat)", html)
                self.assertIn("<summary>Proof</summary>", html)
                self.assertNotIn('href="https://example.org/groups"', html)
                overview = (root / 'output/libraries/pro-c-groups/index.html').read_text()
                self.assertIn('href="https://example.org/groups"', overview)
                self.assertNotIn(".bib", html)
                sitemap = ET.parse(root / "output/sitemap-guides.xml")
                self.assertEqual(len(sitemap.getroot()), 2)
                index = ET.parse(root / "output/sitemap.xml")
                namespace = "{http://www.sitemaps.org/schemas/sitemap/0.9}"
                self.assertEqual(index.getroot().tag, namespace + "sitemapindex")
                self.assertEqual([loc.text for loc in index.findall(".//" + namespace + "loc")],
                                 [guides.SITE_URL + "sitemap-guides.xml"])
                guides.build(root, root / "output", root / "sources")
                with patch.dict(guides.REPOSITORIES, {}, clear=True):
                    guides.build(root, root / "output", root / "sources", write_lock=True)
                self.assertFalse(result.exists())
                self.assertFalse((root / "output/libraries/pro-c-groups/index.html").exists())
                guides.build(root, root / "output", root / "sources", write_lock=True)
                snapshot["fingerprints"]["pro-c-groups/example/Example.result"] = "changed"
                with self.assertRaisesRegex(guides.SourceError, "review required"):
                    guides.build(root, root / "failed-output", root / "sources")
                self.assertFalse((root / "failed-output").exists())


if __name__ == "__main__":
    unittest.main()
