# NYLL website

These rules apply to the mathematical guides, the home page and their generators.
The public Lean 4.36 guide layout at commit `62bbd45d` is the reference for theorem pages.

## Theorem pages

- Write in English. Give a precise title and a short lead explaining the result.
- Use one **Mathematical statement** section. Introduce the objects, hypotheses
  and notation, then state the conclusion in a displayed TeX formula with
  `$$...$$`. Use additional paragraphs when quantifiers, functoriality or a
  special case need explanation. Keep formulas legible on a phone.
- Specify domains, codomains, the direction of maps and the range of indices.
  Explain any named condition in the Lean statement. Distinguish existence,
  uniqueness, injectivity, density and surjectivity. Preserve the assumptions
  and the strength of the linked declarations, including any marking or choice
  of base point. Check the definitions used by bundled results.
- Follow with **Lean code**. Keep the statement visible, the proof or
  construction expandable, and the context, source credits and links intact.
  Keep permanent routes and declaration targets stable.
- Do not print a separate hypotheses block, a bibliography, citation numbers
  or a References section on a theorem page. Keep precise citations in the
  editorial data.

## Overviews and navigation

- Give each book or article a single bibliography record per guide. Use its
  author, title, publication details and a stable link. Reuse its `work` ID
  even when different results cite different theorems, pages or URLs in it.
  List each cited work once on the library overview, without theorem numbers.
- Keep **Further results in NYLL** in the same list as the standalone guides.
  Keep the prominent **Browse all 18 subject areas** link to `./browse/`.

## Review before publishing

Follow [the guide build instructions](site/guides/README.md). Run the Python
tests and the Node route tests. Generate the source browser and all guides from
the same revision. Check the published links, displayed mathematics and mobile
layout, including every affected result. Preserve the declaration review lock
for editorial changes. Only refresh it after reviewing changed Lean inputs.
