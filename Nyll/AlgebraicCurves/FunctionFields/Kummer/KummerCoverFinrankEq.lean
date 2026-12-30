/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.KummerExtension

/-! # The degree of a prime Kummer extension -/

@[expose] public section

open Polynomial

/-- A splitting field of an irreducible prime Kummer polynomial has the prime degree. -/
theorem AlgebraicCurve.KummerCover.finrank_eq {F L : Type*} [Field F] [Field L] [Algebra F L]
    {p : ℕ} [hp : Fact p.Prime] {f : F} [IsSplittingField F L (X ^ p - C f)]
    (hζ : (primitiveRoots p F).Nonempty) (hf : ∀ g : F, g ^ p ≠ f) :
    Module.finrank F L = p :=
  finrank_of_isSplittingField_X_pow_sub_C hζ (irreducible_X_pow_sub_C_of_prime hp.out hf) L
