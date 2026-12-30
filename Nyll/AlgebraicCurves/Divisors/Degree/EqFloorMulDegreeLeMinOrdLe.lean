/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreeArithmetic

/-! # Degree bound by Euclidean division of divisor coefficients -/

@[expose] public section

namespace AlgebraicCurve

/-- The effective remainder contributes nonnegative degree. -/
theorem Divisor.exists_quotient_degree_le {k F : Type*} [Field k] [Field F] [Algebra k F]
    [IsCurveOver k F] (D : Divisor k F) (d : ℤ) (hd : d ≠ 0) :
    ∃ E : Divisor k F, (∀ v, E v = D v / d) ∧ d * E.degree ≤ D.degree := by
  let E : Divisor k F := D.mapRange (fun a => a / d) (Int.zero_ediv d)
  have coeff (v : Place k F) : E v = D v / d := by
    unfold E
    rw [Finsupp.mapRange_apply]
  refine ⟨E, coeff, ?_⟩
  have rem : ∀ v, 0 ≤ (D - d • E) v := by
    intro v
    rw [sub_apply, _root_.smul_apply, smul_eq_mul, coeff, mul_comm]
    exact sub_nonneg.mpr (Int.ediv_mul_le _ hd)
  have bound := Divisor.degree_nonneg_of_nonneg rem
  rw [map_sub, map_zsmul, smul_eq_mul] at bound
  exact sub_nonneg.mp bound

theorem exists_divisor_eq_floor_and_mul_degree_le_of_min_ord_le
    (k : Type*) [Field k] [IsAlgClosed k] {F : Type*} [Field F] [Algebra k F]
    (x : F) (hx : Transcendental k x)
    (hfin : FiniteDimensional (IntermediateField.adjoin k ({x} : Set F)) F)
    (f : F) (hf : f ≠ 0)
    (m d : ℕ) (hd : 0 < d) :
    ∃ E : Divisor k F,
      (∀ v : Place k F, E v = ((m : ℤ) * (v.ord f - min 0 (v.ord x))) / (d : ℤ)) ∧
      (d : ℤ) * E.degree ≤ (m : ℤ) * (Module.finrank (IntermediateField.adjoin k ({x} : Set F)) F :
        ℤ) := by
  have : IsCurveOver k F := isCurveOver_of_transcendental_of_perfectField hx hfin
  obtain ⟨P, ordP, degP⟩ := HasPrincipalDivisors.exists_divisor (K := k) f hf
  have poles := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    x hx (Divisor.polePart k x) (Divisor.polePart_apply x)
  obtain ⟨E, coeff, bound⟩ := Divisor.exists_quotient_degree_le
    ((m : ℤ) • (P + Divisor.polePart k x)) d (by exact_mod_cast hd.ne')
  rw [map_zsmul, smul_eq_mul, map_add, degP, zero_add, poles] at bound
  refine ⟨E, ?_, bound⟩
  intro v
  rw [coeff, smul_apply, smul_eq_mul, add_apply, ordP, Divisor.polePart_apply,
    show max 0 (-v.ord x) = -min 0 (v.ord x) by omega, sub_eq_add_neg]

end AlgebraicCurve
