/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Differentials.Local.Uniformizer
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Differentials.Maps.OrdDifferentialMapEq
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental

import Nyll.AlgebraicCurves.Places.Ramification.FiniteRamification
import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexEqFinrank
import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular

/-!
# A finite extension with injective restriction of places has degree one

Every fibre has a single point and the residue degrees are one. If the field
degree exceeded one, every point would lie in the finite ramification locus.
-/

public section

namespace AlgebraicCurves.Places.Proofs
namespace Surjective_algebraMap_of_injective_restrict_place_of_isAlgClosed

open AlgebraicCurve

namespace P2mKcDegreeOneByInjectivePlaces

section PlaceFacts

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_maximalIdeal_of_ord_pos (v : Place K F) {f : F} (hf : 0 < v.ord f) :
    ∃ h : f ∈ v.toValuationSubring,
      (⟨f, h⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring :=
  v.vanishesAt_iff.mpr (.inr hf)

theorem isUnit_algebraMap (v : Place K F) {a : K} (ha : a ≠ 0) :
    IsUnit (⟨algebraMap K F a, v.algebraMap_mem' a⟩ : v.toValuationSubring) :=
  ha.isUnit.map (algebraMap K v.toValuationSubring)

theorem eq_of_ord_sub_algebraMap_pos (v : Place K F) (t : F) {c c' : K}
    (hc : 0 < v.ord (t - algebraMap K F c)) (hc' : 0 < v.ord (t - algebraMap K F c')) :
    c = c' := by
  have left := v.vanishesAt_iff.mpr (.inr hc)
  have right := v.vanishesAt_iff.mpr (.inr hc')
  have diff := right.sub left
  rw [sub_sub_sub_cancel_left, ← map_sub] at diff
  obtain ⟨_, nonunit⟩ := diff
  apply sub_eq_zero.mp
  by_contra ne
  exact (IsLocalRing.mem_maximalIdeal _).mp nonunit (isUnit_algebraMap v ne)

end PlaceFacts

section TotalRamification

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F']

theorem ramificationIndex_eq_finrank [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F']
    (hinj : Function.Injective (fun w : Place K F' => w.restrict F)) (w : Place K F') :
    w.ramificationIndex F = Module.finrank F F' := by
  have total := (w.restrict F).sum_ramificationIndex_eq_finrank (F' := F')
    ((w.restrict F).isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
    (fun u _ => u.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _))
  rw [Finset.sum_eq_single_of_mem w (w.restrict_mem_fiber (F := F))
    (fun u hu ne => (ne (hinj (Place.mem_fiber.mp hu))).elim)] at total
  exact_mod_cast total

end TotalRamification

theorem differentialCoeff_D_regular {K F' : Type*} [Field K] [Field F'] [Algebra K F']
    [PerfectField K] [Algebra.EssFiniteType K F'] [IsCurveOver K F']
    [∀ w : Place K F', w.DCoordGenerates]
    (w : Place K F') (u : F') (_hu : u ≠ 0) (hord : w.ord u = 0) :
    w.differentialCoeff (KaehlerDifferential.D K F' u) = 0 ∨
      0 ≤ w.ord (w.differentialCoeff (KaehlerDifferential.D K F' u)) :=
  .inr (w.integral_iff_order.mp (w.differentialCoeff_D_mem_of_mem
    (w.integral_iff_order.mpr hord.ge)))

theorem finite_place_of_one_lt (K F F' : Type) [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K F']
    [Algebra.EssFiniteType K F'] [Module.Finite F F']
    (hinj : Function.Injective (fun w : Place K F' => w.restrict F))
    (hn : 1 < Module.finrank F F') : Finite (Place K F') := by
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  apply Set.finite_univ_iff.mp
  refine (finite_setOf_ramificationIndex_ne_one (K := K) (F := F) (F' := F')).subset ?_
  intro w _
  exact (ramificationIndex_eq_finrank hinj w).trans_ne hn.ne'

theorem infinite_place (K F' : Type) [Field K] [Field F'] [Algebra K F'] [IsAlgClosed K]
    [CharZero K] [IsCurveOver K F'] [Algebra.EssFiniteType K F'] : Infinite (Place K F') := by
  obtain ⟨t, ht, finite, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F')
  obtain ⟨v, _⟩ := Place.exists_ord_neg_of_transcendental t ht
  exact IsCurveOver.infinite_places v

end P2mKcDegreeOneByInjectivePlaces

open P2mKcDegreeOneByInjectivePlaces in
theorem _root_.AlgebraicCurve.surjective_algebraMap_of_injective_restrict_place_of_isAlgClosed
    (K F F' : Type) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
      [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [Algebra.EssFiniteType K F] [IsCurveOver K F']
      [Algebra.EssFiniteType K F']
    [Module.Finite F F']
    (hinj : Function.Injective (fun w : Place K F' => w.restrict F)) :
    Function.Surjective (algebraMap F F') := by
  have le : Module.finrank F F' ≤ 1 :=
    le_of_not_gt fun h => (infinite_place K F').not_finite (finite_place_of_one_lt K F F' hinj h)
  have one : Module.finrank F F' = 1 := le.antisymm (Nat.succ_le_of_lt Module.finrank_pos)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp one).surjective

end AlgebraicCurves.Places.Proofs.Surjective_algebraMap_of_injective_restrict_place_of_isAlgClosed

attribute [-simp] AlgebraicCurve.Place.differentialCoeff_zero
  AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
