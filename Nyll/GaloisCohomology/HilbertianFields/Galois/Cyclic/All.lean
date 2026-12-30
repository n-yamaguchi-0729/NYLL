/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.ArtinSchreier
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Disjoint
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Generators
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.GenericArtinSchreier
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Irreducible
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Kummer
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Sequence

/-!
# Cyclic extensions over Hilbertian fields

Generic Kummer and Artin–Schreier equations retain their Galois groups
under extensions of the constant field. Their specializations realize
linearly disjoint sequences of cyclic Galois extensions, with explicit
parameters and minimal polynomials for the generators.
-/
