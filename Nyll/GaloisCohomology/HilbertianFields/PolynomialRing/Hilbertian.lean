/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.PolynomialRing.Specialization
public import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Rational function fields are Hilbertian

This holds over every coefficient field.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable (K : Type*) [Field K]

/-- The fraction field of a polynomial ring over a field is Hilbertian. -/
theorem isHilbertian_polynomial_fractionRing (L : Type*) [Field L] [Algebra K[X] L]
    [IsFractionRing K[X] L] : IsHilbertian L := by
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := exists_polynomial_mem_hilbertSet K s q hq hs
  exact ⟨_, ha⟩

/-- **Hilbert irreducibility for rational functions** in one variable over
an arbitrary field. -/
theorem isHilbertian_ratFunc : IsHilbertian (RatFunc K) :=
  isHilbertian_polynomial_fractionRing K (RatFunc K)

end HilbertianFields
