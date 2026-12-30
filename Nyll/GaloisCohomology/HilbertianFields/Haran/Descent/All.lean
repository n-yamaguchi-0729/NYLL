/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Constants
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Denominators
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.FixedGenerator
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Generator
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.IntegralGenerator
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Parameters
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.RootField
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Specialization
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.StableField

/-!
# Galois descent for Haran's criterion

For a generically separable polynomial split in an ambient field with
an action extending the constant Galois group, the field of roots
over the enlarged constants descends to a finite separable fixed field.
One can take a single invariant generator satisfying a monic irreducible
equation in the original parameter ring.
-/
