/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Places.ValuationRings.EqCoeMemNonunitsIff

import Mathlib.Algebra.Module.Submodule.Union
import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.IntegralCriterion
import StacksFrontier.RingTheory.IntegralClosure.DedekindDomain
import StacksFrontier.RingTheory.Polynomial.EverywhereUnramifiedDegree

/-!
# Holomorphy rings away from finitely many places

One Riemann–Roch space, avoiding finitely many proper subspaces, produces
a coordinate with prescribed poles. Testing against valuation rings identifies
the ring of regular functions with the normalization over this coordinate.
Stacks 09IG then supplies Dedekindness without a separability argument.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_isDedekindDomain_iInf_toSubring_and_isMaximal_iff_of_finset_nonempty
open _root_.AlgebraicCurve.Place in
open _root_.IsDedekindDomain.HeightOneSpectrum in
attribute [-instance]
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.Pic0.instModuleZModTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instSMulTorsion
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
  AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK
  AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar
  kw_ffgc_finiteDimensional_adicCompletion
  kw_ffgc_isScalarTower_integersIntegersCompletion
  ModularCurve.KwF4gRRTate.instAlgebraKAdicCompletionIntegers
  kw_ffgc_continuousSMul_adicCompletionComap
  kw_ffgc_isScalarTower_integersCompletionCompletion
  instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal
attribute [-instance] AlgebraicCurve.instHasCanonicalLocalResidueK
   AlgebraicCurve.instHasLocalResidue
  AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver
  AlgebraicCurve.HasSeparableResidue.of_perfectField
  AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom
  AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.KwNo6Pin.isLocalRing_completion
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
  AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv
  AlgebraicCurve.SemilinearAut.smul_def
attribute [-simp] AlgebraicCurve.SemilinearAut.smul_single
  AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
  AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut
  AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
  AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom
  AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
attribute [-simp] AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some
  AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint
  AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec
  AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe
  AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq
  AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec
  AlgebraicCurve.Place.adicCompletionComapIntegers_coe
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec
  AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring
  ModularCurve.Lg37.Lg37CompletionSection.mk.injEq
  AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq
  AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq
  ModularCurve.Lg37.Lg37CompletionSection.mk.sizeOf_spec
  AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec
  AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule
  AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq
  AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq

open IsLocalRing WithZero
open scoped IntermediateField

namespace AlgebraicCurve
open _root_.AlgebraicCurve

namespace HolomorphyRingAux

section Ord

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (v : Place k K)

theorem not_mem_of_ord_neg {f : K} (hf : v.ord f < 0) : f ∉ v.toValuationSubring :=
  fun h => (v.integral_iff_order.mp h).not_gt hf

theorem isUnit_algebraMap {a : k} (ha : a ≠ 0) :
    IsUnit (⟨algebraMap k K a, v.algebraMap_mem' a⟩ : v.toValuationSubring) := by
  exact ha.isUnit.map (algebraMap k v.toValuationSubring)

theorem neg_le_ord_of_mem {D : Divisor k K} {f : K} (hf : f ∈ LSpace D) (hf0 : f ≠ 0)
    (w : Place k K) : -D w ≤ w.ord f :=
  ((mem_lSpace_iff_ord.mp hf).resolve_left hf0) w

end Ord

section RR

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [IsCurveOver k K] [Algebra.EssFiniteType k K]

omit [Algebra.EssFiniteType k K] in
private theorem degree_single (v : Place k K) (n : ℤ) : Divisor.degree (Finsupp.single v n) = n :=
  by
  rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed v, Nat.cast_one, mul_one]
omit [Algebra.EssFiniteType k K] in
theorem degree_eq_sum (D : Divisor k K) : D.degree = ∑ v ∈ D.support, D v := by
  simp only [Divisor.degree_sum, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]

theorem ell_eq (D : Divisor k K) (hD : 2 * (genusFF k K : ℤ) - 1 ≤ D.degree) :
    (ell D : ℤ) = D.degree + 1 - (genusFF k K : ℤ) := by
  obtain ⟨x, hx, hfin, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := K)
  exact AlgebraicCurve.ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable k x hx hfin
    hsep D hD

theorem lSpace_lt {D E : Divisor k K} (hDE : D ≤ E) (hD : 2 * (genusFF k K : ℤ) - 1 ≤ D.degree)
    (hlt : D.degree < E.degree) : LSpace D < LSpace E := by
  refine lt_of_le_not_ge (lSpace_mono hDE) fun rev => ?_
  have same : ell E = ell D := by
    unfold ell
    rw [le_antisymm rev (lSpace_mono hDE)]
  have bound := ell_eq E (hD.trans hlt.le)
  rw [same, ell_eq D hD] at bound
  omega

omit [IsAlgClosed k] [IsCurveOver k K] [Algebra.EssFiniteType k K] in
theorem ord_lt_of_mem_of_not_mem {D E : Divisor k K} {Q : Place k K} (hDE : ∀ v, v ≠ Q → D v = E v)
    {f : K} (hfE : f ∈ LSpace E) (hfD : f ∉ LSpace D) : f ≠ 0 ∧ Q.ord f < -D Q := by
  have nz : f ≠ 0 := fun e => hfD (e.symm ▸ (LSpace D).zero_mem)
  have failure : ¬∀ v, -D v ≤ v.ord f :=
    fun h => hfD (mem_lSpace_iff_ord.mpr (Or.inr h))
  obtain ⟨v, bad⟩ := not_forall.mp failure
  have same : v = Q := by
    by_contra ne
    rw [hDE v ne] at bad
    exact bad (neg_le_ord_of_mem hfE nz v)
  exact ⟨nz, same ▸ lt_of_not_ge bad⟩

end RR

section Avoid

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

theorem exists_mem_not_mem_not_mem {V U₁ U₂ : Submodule R M} (h₁ : ¬V ≤ U₁) (h₂ : ¬V ≤ U₂) :
    ∃ x ∈ V, x ∉ U₁ ∧ x ∉ U₂ := by
  by_contra covered
  have split (x : M) (hx : x ∈ V) : x ∈ U₁ ∨ x ∈ U₂ :=
    or_iff_not_imp_left.mpr fun a => Classical.byContradiction fun b => covered ⟨x, hx, a, b⟩
  obtain ⟨x, hx, outside⟩ := Set.not_subset.mp h₁
  obtain ⟨y, hy, outside'⟩ := Set.not_subset.mp h₂
  rcases split (x - y) (V.sub_mem hx hy) with h | h
  · have bad := U₁.add_mem h ((split y hy).resolve_right outside')
    rw [sub_add_cancel] at bad
    exact outside bad
  · have bad := U₂.sub_mem ((split x hx).resolve_left outside) h
    rw [sub_sub_cancel] at bad
    exact outside' bad

end Avoid

section Outside

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [IsCurveOver k K] [Algebra.EssFiniteType k K]

private theorem exactOrders (D : Divisor k K) (high : 2 * (genusFF k K : ℤ) ≤ D.degree)
    (T : Finset (Place k K)) :
    ∃ f ∈ LSpace D, ∀ v ∈ T, f ≠ 0 ∧ v.ord f = -D v := by
  classical
  let E (v : Place k K) := D - Finsupp.single v (1 : ℤ)
  let U (v : T) := (LSpace (E v)).comap (LSpace D).subtype
  have proper (v : T) : U v ≠ ⊤ := by
    have deg : (E v).degree = D.degree - 1 := by unfold E; rw [map_sub, degree_single]
    have lt : LSpace (E v) < LSpace D :=
      lSpace_lt (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)) (by omega) (by omega)
    intro eq
    apply lt.not_ge
    intro f hf
    exact (show (⟨f, hf⟩ : LSpace D) ∈ U v by rw [eq]; trivial)
  obtain ⟨f, avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  refine ⟨f, f.property, fun v hv => ?_⟩
  have outside : (f : K) ∉ LSpace (E v) := avoid ⟨v, hv⟩
  obtain ⟨nz, upper⟩ := ord_lt_of_mem_of_not_mem (Q := v) (D := E v)
    (fun w ne => by
      unfold E
      rw [sub_apply, Finsupp.single_eq_of_ne ne, sub_zero]) f.property outside
  have lower := neg_le_ord_of_mem f.property nz v
  unfold E at upper
  rw [sub_apply, Finsupp.single_eq_same] at upper
  exact ⟨nz, by omega⟩

private theorem prescribed (N : Finset (Place k K)) (q : Place k K) (hq : q ∈ N)
    (v : Place k K) (hv : v ∉ N) (n : ℕ) :
    ∃ f : K, (∀ w, w ∉ N → f ∈ w.toValuationSubring) ∧
      (∀ w ∈ N, f ∉ w.toValuationSubring) ∧ f ≠ 0 ∧ v.ord f = n := by
  classical
  let m : ℤ := 2 * (genusFF k K : ℤ) + n
  let D : Divisor k K := (∑ w ∈ N, Finsupp.single w (1 : ℤ)) +
    Finsupp.single q m - Finsupp.single v (n : ℤ)
  have high : 2 * (genusFF k K : ℤ) ≤ D.degree := by
    simp only [D, map_sub, map_add, map_sum, degree_single, Finset.sum_const, nsmul_eq_mul,
      mul_one, m]
    omega
  have atPlace (w : Place k K) : D w =
      (if w ∈ N then 1 else 0) + (if q = w then m else 0) -
        (if v = w then (n : ℤ) else 0) := by
    simp only [D, sub_apply, add_apply, sum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq, @eq_comm _ w q, @eq_comm _ w v]
  obtain ⟨f, mem, exactAt⟩ := exactOrders D high (insert v N)
  obtain ⟨nz, order⟩ := exactAt v (Finset.mem_insert_self _ _)
  have qv : q ≠ v := fun h => hv (h ▸ hq)
  rw [atPlace, ite_eq_right hv, ite_eq_right qv, ite_eq_left rfl, add_zero,
    zero_sub, neg_neg] at order
  refine ⟨f, fun w hw => ?_, fun w hw => ?_, nz, order⟩
  · have lower := neg_le_ord_of_mem mem nz w
    have ne : q ≠ w := fun h => hw (h ▸ hq)
    rw [atPlace, ite_eq_right hw, ite_eq_right ne] at lower
    apply w.integral_iff_order.mpr
    split at lower <;> omega
  · have eq := (exactAt w (Finset.mem_insert_of_mem hw)).2
    have ne : v ≠ w := fun h => hv (h.symm ▸ hw)
    rw [atPlace, ite_eq_left hw, ite_eq_right ne] at eq
    apply not_mem_of_ord_neg w
    have hm : 0 ≤ m := by unfold m; omega
    split at eq <;> omega

private theorem onePole (q v : Place k K) (ne : q ≠ v) (n : ℕ) :
    ∃ f : K, f ∉ q.toValuationSubring ∧ (∀ w, w ≠ q → f ∈ w.toValuationSubring) ∧
      f ≠ 0 ∧ v.ord f = n := by
  classical
  obtain ⟨f, reg, pole, nz, ord⟩ := prescribed {q} q (Finset.mem_singleton_self q) v
    (fun h => ne (Finset.mem_singleton.mp h).symm) n
  exact ⟨f, pole q (Finset.mem_singleton_self q),
    fun w h => reg w (mt Finset.mem_singleton.mp h), nz, ord⟩

theorem exists_pole_only_at (Q₀ : Place k K) :
    ∃ f : K, f ∉ Q₀.toValuationSubring ∧ ∀ v : Place k K, v ≠ Q₀ → f ∈ v.toValuationSubring := by
  classical
  have : Infinite (Place k K) := IsCurveOver.infinite_places Q₀
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset ({Q₀} : Finset (Place k K))
  obtain ⟨f, pole, reg, _⟩ := onePole Q₀ v
    (fun h => hv (Finset.mem_singleton.mpr h.symm)) 0
  exact ⟨f, pole, reg⟩

omit [Algebra.EssFiniteType k K] in
theorem exists_not_mem_finset (Q₀ : Place k K) (T : Finset (Place k K)) :
    ∃ v : Place k K, v ∉ T := by
  have : Infinite (Place k K) := IsCurveOver.infinite_places Q₀
  exact Infinite.exists_notMem_finset T

end Outside

section TheFunction

variable {k K : Type*} [Field k] [IsAlgClosed k] [Field K] [Algebra k K]
  [IsCurveOver k K] [Algebra.EssFiniteType k K]

theorem exists_piece (Q v₀ : Place k K) (hQ : Q ≠ v₀) :
    ∃ s : K, s ∉ Q.toValuationSubring ∧ (∀ v, v ≠ Q → s ∈ v.toValuationSubring) ∧
      v₀.adicValuation s ≤ exp (-2 : ℤ) := by
  obtain ⟨s, pole, reg, nz, order⟩ := onePole Q v₀ hQ 2
  exact ⟨s, pole, reg, (v₀.valuation_bound_iff s 2).mpr (Or.inr (by omega))⟩

theorem exists_piece₀ (Q₀ v₀ : Place k K) (hQ : Q₀ ≠ v₀) :
    ∃ s : K, s ∉ Q₀.toValuationSubring ∧ (∀ v, v ≠ Q₀ → s ∈ v.toValuationSubring) ∧
      v₀.adicValuation s = exp (-1 : ℤ) := by
  obtain ⟨s, pole, reg, nz, order⟩ := onePole Q₀ v₀ hQ 1
  refine ⟨s, pole, reg, ?_⟩
  rw [v₀.adicValuation_eq_exp_neg_ord nz, order, Nat.cast_one]

theorem exists_fn (N : Finset (Place k K)) (hN : N.Nonempty) :
    ∃ t : K, (∀ v, v ∉ N → t ∈ v.toValuationSubring) ∧ (∀ Q ∈ N, t ∉ Q.toValuationSubring) ∧
      ∃ v₀ : Place k K, v₀ ∉ N ∧ v₀.ord t = 1 := by
  obtain ⟨q, hq⟩ := hN
  obtain ⟨v, hv⟩ := exists_not_mem_finset q N
  obtain ⟨f, regular, poles, _, order⟩ := prescribed N q hq v hv 1
  exact ⟨f, regular, poles, v, hv, order.trans Nat.cast_one⟩

end TheFunction

section FieldTheory

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem transcendental_of_not_mem [IsAlgClosed k] {t : K} (Q : Place k K)
    (ht : t ∉ Q.toValuationSubring) : Transcendental k t := by
  intro alg
  exact ht (Q.mem_toValuationSubring_of_isIntegral
    (alg.isIntegral.tower_top (A := Q.toValuationSubring)))

theorem mem_of_isIntegral_of_le {A₀ : Subalgebra k K} (O : ValuationSubring K)
    (hle : ∀ a ∈ A₀, a ∈ O) {y : K} (hy : IsIntegral A₀ y) : y ∈ O := by
  let : Algebra A₀ O := (A₀.val.toRingHom.codRestrict O.toSubring
    (fun a => hle _ a.property)).toAlgebra
  have : IsScalarTower A₀ O K := IsScalarTower.of_algebraMap_eq' rfl
  exact LocalSubring.mem_of_isMax_of_isIntegral O.isMax_toLocalSubring (hy.tower_top (A := O))

end FieldTheory

section Main

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem mem_iInf_iff {N : Finset (Place k K)} {x : K} :
    x ∈ (⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring) ↔
      ∀ Q : Place k K, Q ∉ N → x ∈ Q.toValuationSubring := by
  simp only [Subring.mem_iInf]
  rfl

/-- The algebra of functions regular at every place outside the specified finite set. -/
def holRing (N : Finset (Place k K)) : Subalgebra k K :=
  { (⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring).toSubsemiring with
    algebraMap_mem' := fun c => mem_iInf_iff.mpr fun Q _ => Q.algebraMap_mem' c }

theorem mem_holRing_iff {N : Finset (Place k K)} {x : K} :
    x ∈ holRing N ↔ ∀ Q : Place k K, Q ∉ N → x ∈ Q.toValuationSubring :=
  mem_iInf_iff

/-- The center ideal of a place on a subalgebra contained in its valuation ring. -/
def centre (C : Subalgebra k K) (Q : Place k K) (hQ : ∀ c : C, (c : K) ∈ Q.toValuationSubring) :
    Ideal C :=
  (maximalIdeal Q.toValuationSubring).comap (C.val.toRingHom.codRestrict Q.toValuationSubring hQ)

theorem mem_centre_iff {C : Subalgebra k K} {Q : Place k K}
    (hQ : ∀ c : C, (c : K) ∈ Q.toValuationSubring) (g : C) :
    g ∈ centre C Q hQ ↔ (g : K) = 0 ∨ 0 < Q.ord (g : K) := by
  rw [centre, Ideal.mem_comap]
  exact Q.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (hQ g)

theorem isPrime_centre {C : Subalgebra k K} {Q : Place k K}
    (hQ : ∀ c : C, (c : K) ∈ Q.toValuationSubring) : (centre C Q hQ).IsPrime :=
  Ideal.comap_isPrime _ _

theorem mem_nonunits_iff_of_mem (v : Place k K) {g : K} (hg : g ∈ v.toValuationSubring) :
    g ∈ v.toValuationSubring.nonunits ↔ g = 0 ∨ 0 < v.ord g := by
  exact (v.toValuationSubring.coe_mem_nonunits_iff (a := ⟨g, hg⟩)).trans
    (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hg)

theorem exists_inv_not_mem (C : Subalgebra k K) [IsFractionRing C K] (Q : Place k K)
    (hQ : ∀ c : C, (c : K) ∈ Q.toValuationSubring) :
    ∃ c : C, c ≠ 0 ∧ (c : K)⁻¹ ∉ Q.toValuationSubring := by
  obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr Q.ne_top')
  obtain ⟨a, b, hb, eq⟩ := IsFractionRing.div_surjective (A := C) x
  refine ⟨b, nonZeroDivisors.ne_zero hb, fun inv => hx ?_⟩
  rw [← eq, div_eq_mul_inv]
  exact mul_mem (hQ a) inv

variable [IsAlgClosed k] [IsCurveOver k K] [Algebra.EssFiniteType k K]

theorem holRing_structure (N : Finset (Place k K)) (hN : N.Nonempty) :
    IsDedekindDomain (holRing N) ∧ IsFractionRing (holRing N) K ∧
      ∃ t : K, t ∈ holRing N ∧ ∀ Q ∈ N, t ∉ Q.toValuationSubring := by
  obtain ⟨t, regular, poles, _⟩ := exists_fn N hN
  obtain ⟨q, hq⟩ := hN
  have tr := transcendental_of_not_mem q (poles q hq)
  obtain ⟨x, _, fin, _⟩ := IsCurveOver.exists_separating_transcendental (K := k) (F := K)
  have : FiniteDimensional k⟮t⟯ K := finiteDimensional_adjoin_of_transcendental x tr
  let A := Algebra.adjoin k ({t} : Set K)
  have : IsPrincipalIdealRing A := Polynomial.isPrincipalIdealRing_adjoin k tr
  have ht : t ∈ holRing N := mem_holRing_iff.mpr regular
  have incl : A ≤ holRing N := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  let : Algebra A (holRing N) := (Subalgebra.inclusion incl).toRingHom.toAlgebra
  have : IsScalarTower A (holRing N) K := IsScalarTower.of_algebraMap_eq' rfl
  have : IsIntegralClosure (holRing N) A K := by
    refine ⟨Subtype.val_injective, fun {y} => ?_⟩
    constructor
    · intro hy
      exact ⟨⟨y, mem_holRing_iff.mpr fun w hw =>
        w.mem_toValuationSubring_of_isIntegral_adjoin (regular w hw) hy⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      change IsIntegral A.toSubring (b : K)
      apply A.toSubring.isIntegral_of_mem_all_valuationSubrings
      intro O contains
      rcases eq_or_ne O ⊤ with rfl | proper
      · exact ValuationSubring.mem_top _
      obtain ⟨w, eq⟩ := Place.exists_of_valuationSubring_of_finiteDimensional t O
        (fun a : k => contains (A.algebraMap_mem a)) proper
      have wt : t ∈ w.toValuationSubring := eq.symm ▸
        (show t ∈ O from contains (Algebra.self_mem_adjoin_singleton k t))
      have outside : w ∉ N := fun hw => poles w hw wt
      exact eq ▸ (mem_holRing_iff.mp b.property w outside)
  exact ⟨(IsIntegralClosure.isDedekindDomain_and_comap_surjective_and_quasiFinite
      A k⟮t⟯ K (holRing N)).1,
    IsIntegralClosure.isFractionRing_of_finite_extension A k⟮t⟯ K (holRing N), t, ht, poles⟩

theorem holRing_dictionary (N : Finset (Place k K)) (hN : N.Nonempty) :
    IsDedekindDomain ↥(holRing N) ∧
    (∀ 𝔪 : Ideal ↥(holRing N), 𝔪.IsMaximal →
      ∃! Q : Place k K, Q ∉ N ∧
        ∀ g : ↥(holRing N), g ∈ 𝔪 ↔ (g : K) = 0 ∨ 0 < Q.ord (g : K)) ∧
    (∀ Q : Place k K, Q ∉ N →
      ∃ 𝔪 : Ideal ↥(holRing N), 𝔪.IsMaximal ∧
        ∀ g : ↥(holRing N), g ∈ 𝔪 ↔ (g : K) = 0 ∨ 0 < Q.ord (g : K)) ∧
    (∀ 𝔭 : Ideal ↥(holRing N), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭.IsMaximal) := by
  obtain ⟨dedekind, fraction, t, ht, poles⟩ := holRing_structure N hN
  let C := holRing N
  have regular (v : Place k K) (hv : v ∉ N) (a : C) : (a : K) ∈ v.toValuationSubring :=
    mem_holRing_iff.mp a.property v hv
  have closed (v : Place k K) (hv : v ∉ N) : (centre C v (regular v hv)).IsMaximal :=
    (isPrime_centre (regular v hv)).isMaximal (v.center_ne_bot (R := C) (regular v hv))
  refine ⟨dedekind, ?_, fun v hv => ⟨_, closed v hv, mem_centre_iff (regular v hv)⟩,
    fun _ prime nz => prime.isMaximal nz⟩
  intro m maximal
  have ne : m ≠ ⊥ := by
    obtain ⟨q, hq⟩ := hN
    obtain ⟨v, hv⟩ := exists_not_mem_finset q N
    intro zero
    have same := maximal.eq_of_le (closed v hv).ne_top (zero.le.trans bot_le)
    exact v.center_ne_bot (R := C) (regular v hv) (same.symm.trans zero)
  let p : IsDedekindDomain.HeightOneSpectrum C := ⟨m, maximal.isPrime, ne⟩
  let v : Place k K := Place.ofHeightOneSpectrum (K := k) p
  have integral (a : C) : (a : K) ∈ v.toValuationSubring :=
    (Valuation.mem_valuationSubring_iff (p.valuation K) _).mpr (p.valuation_le_one a)
  have outside : v ∉ N := fun hv => poles v hv (integral ⟨t, ht⟩)
  have detect (a : C) : a ∈ m ↔ (a : K) = 0 ∨ 0 < v.ord a := by
    rw [← v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (integral a),
      ValuationSubring.valuation_lt_one_iff]
    exact (p.valuation_lt_one_iff_mem a).symm.trans
      (Valuation.isEquiv_valuation_valuationSubring (p.valuation K)).lt_one_iff_lt_one
  refine ⟨v, ⟨outside, detect⟩, fun w hw => ?_⟩
  apply Place.eq_of_forall_coe_mem_nonunits_iff_of_isDedekindDomain C w v (regular w hw.1) integral
  exact fun a => (mem_nonunits_iff_of_mem w (regular w hw.1 a)).trans
    ((hw.2 a).symm.trans ((detect a).trans (mem_nonunits_iff_of_mem v (integral a)).symm))

end Main

end HolomorphyRingAux

end AlgebraicCurve

open _root_.AlgebraicCurves.Places.Proofs in
open _root_.AlgebraicCurve in
open Place_isDedekindDomain_iInf_toSubring_and_isMaximal_iff_of_finset_nonempty.AlgebraicCurve in
theorem
  _root_.AlgebraicCurve.Place.isDedekindDomain_iInf_toSubring_and_isMaximal_iff_of_finset_nonempty
    {k : Type*} [Field k] [IsAlgClosed k] {K : Type*} [Field K] [Algebra k K]
    [IsCurveOver k K] [Algebra.EssFiniteType k K]
    (N : Finset (Place k K)) (hN : N.Nonempty) :
    IsDedekindDomain ↥(⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring) ∧
    (∀ 𝔪 : Ideal ↥(⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring), 𝔪.IsMaximal →
      ∃! Q : Place k K, Q ∉ N ∧
        ∀ g : ↥(⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring), g ∈ 𝔪 ↔ (g : K) = 0
          ∨ 0 < Q.ord (g : K)) ∧
    (∀ Q : Place k K, Q ∉ N →
      ∃ 𝔪 : Ideal ↥(⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring), 𝔪.IsMaximal ∧
        ∀ g : ↥(⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring), g ∈ 𝔪 ↔ (g : K) = 0
          ∨ 0 < Q.ord (g : K)) ∧
    (∀ 𝔭 : Ideal ↥(⨅ (Q : Place k K) (_ : Q ∉ N), Q.toValuationSubring.toSubring), 𝔭.IsPrime → 𝔭 ≠
      ⊥ → 𝔭.IsMaximal) :=
  AlgebraicCurve.HolomorphyRingAux.holRing_dictionary N hN
end Place_isDedekindDomain_iInf_toSubring_and_isMaximal_iff_of_finset_nonempty
end AlgebraicCurves.Places.Proofs
end ProofImplementation

attribute [-simp] AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one
  AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd
  AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply
  AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one
  AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
attribute [-simp] AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
  AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence
  AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv
  AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single
  AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv
  AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut
  AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul
  AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom
  AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
attribute [-simp] AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq
  AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec
  AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq
