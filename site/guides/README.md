# NYLL mathematical guides

These guides cover the eight standalone libraries and a selection from NYLL itself.
The directory name in each URL comes from the persistent guide and entry slugs.
The source browser and result pages read the same revision of the NYLL checkout.
A link to a standalone repository on an overview is separate from the immutable
links to the Lean declarations at that NYLL revision.

## Reproduce the site

Run both commands from the root of a clean public checkout. Use an empty output
directory for the first build. No clones of downstream repositories are needed.

```sh
python3 -B tools/build_site.py --output tmp/site-preview
python3 -B tools/build_guides.py --output tmp/site-preview
python3 -m http.server 8080 --bind 127.0.0.1 --directory tmp/site-preview
```

Open <http://127.0.0.1:8080/>. The static module pages contain statements,
documentation and local assumptions. Proofs and the declaration search index load
from gzip-compressed JSON with the suffix `.json.gzip`. Browser code decodes these
files. Serve them as ordinary static files without assigning an extra content
encoding. The Python builders require only the standard library and Git.

## Maintain an entry

Each top-level guide JSON file contains its overview, bibliography and any earlier
curated essays. Additional results live in `results/`. Each result specifies the
repository, a permanent slug, a short summary, a statement, hypotheses, a work
ID, a precise citation ending in a public URL, a path under `Nyll/` and the name
written in the Lean source. The
builder checks that the name resolves to one declaration in that file. An existing
slug can acquire a new description only if it still refers to the same target.
Reuse the old route or define an explicit redirect to preserve links. Restrict
selection to proved mathematical results and substantial constructions such as
natural isomorphisms. Check all hypotheses and cite the precise source.

Follow the [website rules](../../AGENTS.md). Each theorem page presents the
mathematical statement, then the Lean declaration, proof or construction, local
context and source links. References appear only on the library overview.
Reuse one `work` ID for every result citing the same book or article, including
when section links differ. The `reference` field preserves precise locators for
review without printing them in the bibliography.

The search form accepts result titles, mathematical
terms, modules and Lean names. The source index is lexical. Proof verification
runs separately through the Lean build and proof checks.

## Review changes

Version 3 of `review-lock.json` records fingerprints of the selected declarations,
a digest of each guide's transitive NYLL imports including the selected files,
and digests of the toolchain, Lake configuration and package manifest. If a
dependency changes, review the explanations against the new declarations before
refreshing the lock. A source change after indexing requires a new source build.
Rebuild both steps at the new revision, with `--write-lock` on the guide step
only after review. The ordinary Pages workflow must never write this lock.

```sh
python3 -B tools/build_site.py --output tmp/site-preview
python3 -B tools/build_guides.py --output tmp/site-preview --write-lock
python3 -B tools/build_guides.py --output tmp/site-preview
python3 -B -m unittest discover -s tools/tests
node --test tools/tests/test_site_routes.cjs
```

Commit the reviewed editorial changes and lock together. Keep generated pages
and local preview files outside the source tree.

Copyright © 2026 Naganori Yamaguchi. Apache-2.0. Written with OpenAI Codex.
