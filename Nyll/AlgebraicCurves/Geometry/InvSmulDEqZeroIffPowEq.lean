/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import StacksFrontier.RingTheory.Kaehler.PerfectField

/-! # Vanishing logarithmic differentials in positive characteristic -/

@[expose] public section

/-- Over a perfect constant field, a nonzero function has zero logarithmic differential
if and only if it is a `p`-th power. -/
theorem AlgebraicCurve.inv_smul_D_eq_zero_iff_exists_pow_eq
    {K : Type*} [Field K] [PerfectField K] {F : Type*} [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F]
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : F) (hf : f ≠ 0) :
    f⁻¹ • KaehlerDifferential.D K F f = 0 ↔ ∃ g : F, g ^ p = f := by
  rw [smul_eq_zero, or_iff_right (inv_ne_zero hf)]
  exact KaehlerDifferential.D_eq_zero_iff_exists_pow_eq p f
