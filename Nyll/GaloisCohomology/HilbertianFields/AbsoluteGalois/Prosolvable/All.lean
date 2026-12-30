/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.AlgebraicClosure
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.DenseImages
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.FiniteIndex
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.FixedFields
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.KernelRecognition
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.Nonsolvability
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.NormalSubgroups
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.SolvableSubgroups
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.SubgroupImages

/-!
# Nonsolvability of absolute Galois groups over Hilbertian fields

A symmetric quotient and Weissauer's theorem give Fried–Jarden,
Lemma 19.2.5 and Proposition 19.2.6 on prosolvability. A subgroup
containing a nontrivial normal subgroup cannot even have a subgroup
of finite index with a prosolvable basis.
-/
