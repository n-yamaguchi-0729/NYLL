/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
public import Nyll.AlgebraicCurves.Places.Evaluation.RationalPlaceValues

/-! # Equality of algebra maps by restriction -/

public section

namespace AlgebraicCurve

/-- It suffices to compare values wherever the first function is regular. -/
theorem eq_of_regular_values {K F : Type*} [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K] [IsCurveOver K F] [Nonempty (Place K F)] {x y : F}
    (agree : ∀ w : Place K F, x ∈ w.toValuationSubring →
      y ∈ w.toValuationSubring ∧ w.evalAt x = w.evalAt y) : x = y := by
  apply sub_eq_zero.mp
  apply IsCurveOver.eq_zero_of_vanishesAt_off_finite _
    (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) x)
  intro w off
  have order : w.ord x = 0 := not_ne_iff.mp off
  have hx := w.integral_iff_order.mpr order.ge
  obtain ⟨hy, same⟩ := agree w hx
  have rat := w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w)
  apply w.vanishesAt_iff.mpr
  by_cases ne : x - y = 0
  · exact Or.inl ne
  exact Or.inr (Int.add_one_le_iff.mp ((w.evalAt_eq_zero_iff_one_le_ord rat ne
    (w.toValuationSubring.sub_mem hx hy)).mp
      ((w.evalAt_sub_of_mem rat hx hy).trans (sub_eq_zero.mpr same))))

theorem algHom_eq_of_forall_restrictAlong_eq_of_charZero
    (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (F₀ F₁ : Type) [Field F₀] [Field F₁] [Algebra K F₀] [Algebra K F₁]
    [IsCurveOver K F₀] [Algebra.EssFiniteType K F₀] [IsCurveOver K F₁] [Algebra.EssFiniteType K F₁]
    (φ₁ φ₂ : F₀ →ₐ[K] F₁) (h₁ : φ₁.IsIntegral) (h₂ : φ₂.IsIntegral)
    (h : ∀ w : Place K F₁, w.restrictAlong φ₁ h₁ = w.restrictAlong φ₂ h₂) :
    φ₁ = φ₂ := by
  obtain ⟨t, trans, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F₁)
  obtain ⟨v, _⟩ := Place.exists_ord_neg_of_transcendental t trans
  have : Nonempty (Place K F₁) := ⟨v⟩
  apply AlgHom.ext
  intro f
  apply eq_of_regular_values (K := K)
  intro w regular
  let p := w.restrictAlong φ₁ h₁
  have hf : f ∈ p.toValuationSubring := regular
  have hp := p.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed p)
  have other : w.toValuationSubring.comap φ₂.toRingHom = p.toValuationSubring :=
    congrArg Place.toValuationSubring (h w).symm
  have value (φ : F₀ →ₐ[K] F₁)
      (comap : w.toValuationSubring.comap φ.toRingHom = p.toValuationSubring) :
      w.evalAt (φ f) = p.evalAt f :=
    Place.evalAt_map_eq_of_comap_eq (RingHom.id K) φ.toRingHom φ.commutes p w comap hp hf
  refine ⟨?_, (value φ₁ rfl).trans (value φ₂ other).symm⟩
  change f ∈ w.toValuationSubring.comap φ₂.toRingHom
  rwa [other]

end AlgebraicCurve
