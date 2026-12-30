/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
public import Nyll.AlgebraicCurves.Places.ValuationRings.FiniteSetOfNotMemToValuationSubringOrEvalAtMem
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.AlgebraicCurves.Models.Points.InfinitePlace

import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
import Mathlib.Order.Filter.Cofinite

/-!
# Detecting relations between two field maps by evaluation

Pair functions whose evaluations agree off a finite set. These pairs are
closed under addition and multiplication, so the two product maps agree
after evaluation almost everywhere. A nonzero function cannot evaluate
to zero on this set.
-/

public section

namespace AlgebraicCurves.Places.Proofs.Ker_productMap_eq_of_placeEquiv_restrictAlong

open AlgebraicCurve Filter
open scoped TensorProduct

namespace ZeroLocusKerGC3

variable {K : Type*} [Field K]

theorem isRational {F : Type*} [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F] (v : Place
  K F) :
    v.IsRational := by
  let : Module.Finite K v.ResidueField := IsCurveOver.finiteResidue v
  exact v.residueConstants.surjective

theorem evalAt_add {F : Type*} [Field F] [Algebra K F] (v : Place K F) (hv : v.IsRational) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.evalAt (f + g) = v.evalAt f + v.evalAt g :=
  v.evalAt_add_of_mem hv hf hg

theorem evalAt_zero {F : Type*} [Field F] [Algebra K F] (v : Place K F) : v.evalAt (0 : F) = 0 := by
  rw [← map_zero (algebraMap K F), v.evalAt_algebraMap]

theorem evalAt_restrictAlong {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra K F]
    (φ : E →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral) (R : Place K F) (hR : (R.restrictAlong φ
      hφ).IsRational)
    {x : E} (hx : x ∈ (R.restrictAlong φ hφ).toValuationSubring) :
    R.evalAt (φ x) = (R.restrictAlong φ hφ).evalAt x :=
  Place.evalAt_map_eq_of_comap_eq (RingHom.id K) φ.toRingHom φ.commutes
    (R.restrictAlong φ hφ) R rfl hR hx

theorem mem_restrictAlong_iff {E F : Type*} [Field E] [Field F] [Algebra K E] [Algebra K F]
    (φ : E →ₐ[K] F) (hφ : φ.toRingHom.IsIntegral) (R : Place K F) (x : E) :
    x ∈ (R.restrictAlong φ hφ).toValuationSubring ↔ φ x ∈ R.toValuationSubring := Iff.rfl

theorem finite_setOf_not_mem {F : Type*} [Field F] [Algebra K F] [IsAlgClosed K] [IsCurveOver K F]
  (f : F) :
    {v : Place K F | f ∉ v.toValuationSubring}.Finite := by
  apply (HasPrincipalDivisors.finite_setOf_ord_ne_zero (K := K) f).subset
  exact fun v bad zero => bad (v.integral_iff_order.mpr zero.ge)

section Comparison

variable {E F L : Type*} [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra K F] [Algebra K L]
  [IsAlgClosed K] [IsCurveOver K E] [IsCurveOver K F] [IsCurveOver K L]
  (θ : Place K F → Place K L)

private def agree (x : F) (y : L) : Prop :=
  ∀ᶠ v : Place K F in cofinite, x ∈ v.toValuationSubring ∧ y ∈ (θ v).toValuationSubring ∧
    v.evalAt x = (θ v).evalAt y

omit [IsCurveOver K L] in
private theorem agree_map (a : E →ₐ[K] F) (ha : a.toRingHom.IsIntegral)
    (b : E →ₐ[K] L) (hb : b.toRingHom.IsIntegral)
    (same : ∀ v, (θ v).restrictAlong b hb = v.restrictAlong a ha) (x : E) :
    agree θ (a x) (b x) := by
  have integral : ∀ᶠ v : Place K F in cofinite, a x ∈ v.toValuationSubring :=
    eventually_cofinite.mpr (finite_setOf_not_mem (K := K) (a x))
  apply integral.mono
  intro v hx
  have hy : x ∈ ((θ v).restrictAlong b hb).toValuationSubring := by
    rw [same]
    exact hx
  refine ⟨hx, hy, ?_⟩
  rw [evalAt_restrictAlong a ha v (isRational _) (x := x) hx,
    evalAt_restrictAlong b hb (θ v) (isRational _) hy, same]

private theorem agree_mul {a b : F} {x y : L} (h : agree θ a x) (g : agree θ b y) :
    agree θ (a * b) (x * y) := by
  unfold agree at *
  apply (h.and g).mono
  rintro v ⟨⟨ha, hx, e⟩, hb, hy, d⟩
  exact ⟨mul_mem ha hb, mul_mem hx hy,
    (v.evalAt_mul (isRational _) ha hb).trans ((congrArg₂ (· * ·) e d).trans
      ((θ v).evalAt_mul (isRational _) hx hy).symm)⟩

private theorem agree_add {a b : F} {x y : L} (h : agree θ a x) (g : agree θ b y) :
    agree θ (a + b) (x + y) := by
  unfold agree at *
  apply (h.and g).mono
  rintro v ⟨⟨ha, hx, e⟩, hb, hy, d⟩
  exact ⟨add_mem ha hb, add_mem hx hy,
    (evalAt_add v (isRational _) ha hb).trans ((congrArg₂ (· + ·) e d).trans
      (evalAt_add (θ v) (isRational _) hx hy).symm)⟩

end Comparison

theorem productMap_eq_zero_of_productMap_eq_zero
    {E F F' : Type*} [IsAlgClosed K] [Field E] [Field F] [Field F']
    [Algebra K E] [Algebra K F] [Algebra K F']
    [IsCurveOver K E] [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K F']
    (φ₀ φ₁ : E →ₐ[K] F) (hφ₀ : φ₀.toRingHom.IsIntegral) (hφ₁ : φ₁.toRingHom.IsIntegral)
    (ψ₀ ψ₁ : E →ₐ[K] F') (hψ₀ : ψ₀.toRingHom.IsIntegral) (hψ₁ : ψ₁.toRingHom.IsIntegral)
    (θ : Place K F → Place K F')
    (hθ₀ : ∀ R : Place K F, (θ R).restrictAlong ψ₀ hψ₀ = R.restrictAlong φ₀ hφ₀)
    (hθ₁ : ∀ R : Place K F, (θ R).restrictAlong ψ₁ hψ₁ = R.restrictAlong φ₁ hφ₁)
    (t : E ⊗[K] E) (ht : Algebra.TensorProduct.productMap ψ₀ ψ₁ t = 0) :
    Algebra.TensorProduct.productMap φ₀ φ₁ t = 0 := by
  have paired : agree θ (Algebra.TensorProduct.productMap φ₀ φ₁ t)
      (Algebra.TensorProduct.productMap ψ₀ ψ₁ t) := by
    clear ht
    induction t using TensorProduct.inductionOn with
    | tmul x y =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul]
      exact agree_mul θ (agree_map θ φ₀ hφ₀ ψ₀ hψ₀ hθ₀ x) (agree_map θ φ₁ hφ₁ ψ₁ hψ₁ hθ₁ y)
    | add s t hs ht =>
      rw [map_add, map_add]
      exact agree_add θ hs ht
  rw [ht] at paired
  obtain ⟨u, hu, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  obtain ⟨w, _⟩ := Place.exists_ord_neg_of_transcendental_of_finiteDimensional u hu
  let : Infinite (Place K F) := IsCurveOver.infinite_places w
  let f := Algebra.TensorProduct.productMap φ₀ φ₁ t
  have unit : ∀ᶠ v : Place K F in cofinite, v.ord f = 0 :=
    eventually_cofinite.mpr (HasPrincipalDivisors.finite_setOf_ord_ne_zero f)
  unfold agree at paired
  obtain ⟨v, ⟨_, _, values⟩, order⟩ := (paired.and unit).exists
  by_contra ne
  exact v.evalAt_ne_zero (isRational v) ne order
    (values.trans (evalAt_zero _))

end ZeroLocusKerGC3

open ZeroLocusKerGC3 in
theorem _root_.AlgebraicCurve.ker_productMap_eq_of_placeEquiv_restrictAlong
    {K E F F' : Type*} [Field K] [IsAlgClosed K] [Field E] [Field F] [Field F']
    [Algebra K E] [Algebra K F] [Algebra K F']
    [IsCurveOver K E] [Algebra.EssFiniteType K E] [IsCurveOver K F] [Algebra.EssFiniteType K F]
    [IsCurveOver K F'] [Algebra.EssFiniteType K F']
    (φ₀ φ₁ : E →ₐ[K] F) (hφ₀ : φ₀.toRingHom.IsIntegral) (hφ₁ : φ₁.toRingHom.IsIntegral)
    (ψ₀ ψ₁ : E →ₐ[K] F') (hψ₀ : ψ₀.toRingHom.IsIntegral) (hψ₁ : ψ₁.toRingHom.IsIntegral)
    (θ : Place K F ≃ Place K F')
    (hθ₀ : ∀ R : Place K F, (θ R).restrictAlong ψ₀ hψ₀ = R.restrictAlong φ₀ hφ₀)
    (hθ₁ : ∀ R : Place K F, (θ R).restrictAlong ψ₁ hψ₁ = R.restrictAlong φ₁ hφ₁) :
    RingHom.ker (Algebra.TensorProduct.productMap φ₀ φ₁).toRingHom =
      RingHom.ker (Algebra.TensorProduct.productMap ψ₀ ψ₁).toRingHom := by
  apply SetLike.ext
  intro t
  constructor
  · refine productMap_eq_zero_of_productMap_eq_zero ψ₀ ψ₁ hψ₀ hψ₁ φ₀ φ₁ hφ₀ hφ₁ θ.symm ?_ ?_ t
    · intro v
      rw [← hθ₀, θ.apply_symm_apply]
    · intro v
      rw [← hθ₁, θ.apply_symm_apply]
  · exact productMap_eq_zero_of_productMap_eq_zero φ₀ φ₁ hφ₀ hφ₁ ψ₀ ψ₁ hψ₀ hψ₁ θ hθ₀ hθ₁ t

end AlgebraicCurves.Places.Proofs.Ker_productMap_eq_of_placeEquiv_restrictAlong

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.CurveModel.isProper
  AlgebraicCurve.CurveModel.isIntegral
  AlgebraicCurve.CurveModel.smooth
  AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase
  AlgebraicCurve.CurveModel.isFractionRing_overlap
  AlgebraicCurve.CurveModel.isLocallyNoetherian_glued
  AlgebraicCurve.CurveModel.jacobsonSpace_glued
  AlgebraicCurve.CurveModel.isOpenImmersion_ι₀
  AlgebraicCurve.CurveModel.isIntegral_glued
  AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase
  AlgebraicCurve.CurveModel.compactSpace_glued
  AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing
  AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField
  AlgebraicCurve.CurveModel.isProper_gluedToBase
  AlgebraicCurve.CurveModel.isOpenImmersion_ιU
  AlgebraicCurve.CurveModel.isOpenImmersion_f₀
  AlgebraicCurve.CurveModel.isOpenImmersion_fInf
  AlgebraicCurve.CurveModel.isOpenImmersion_ιInf
  AlgebraicCurve.CurveModel.algebra_overlap_functionField
  AlgebraicCurve.CurveModel.quasiCompact_gluedToBase
  AlgebraicCurve.CurveModel.algebraAdjoin
  AlgebraicCurve.CurveModel.isDedekindDomain_chartRing
  AlgebraicCurve.CurveModel.isIntegralClosure
  AlgebraicCurve.CurveModel.finite_chartRing
  AlgebraicCurve.CurveModel.centre_isPrime
  AlgebraicCurve.CurveModel.isFractionRing_chartRing
  AlgebraicCurve.CurveModel.finiteType_chartRing
  AlgebraicCurve.CurveModel.isNoetherianRing_chartRing
  AlgebraicCurve.CurveModel.isScalarTower_base_adjoin
  AlgebraicCurve.CurveModel.isScalarTower_adjoin
  AlgebraicCurve.CurveModel.chartRing_finitePresentation
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord
  AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec
  AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.ι₀_gluedToBase
  AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
