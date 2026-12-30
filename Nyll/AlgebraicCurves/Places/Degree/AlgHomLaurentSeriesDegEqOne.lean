/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.PowerSeries.Trunc
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.ValuedFieldTheory.Valuation.Completion.LaurentBaseChange

import Nyll.ValuedFieldTheory.Valuation.Completion.DVRAdicCompletionIsDomainDVRIsAdicComplete
import StacksFrontier.RingTheory.DiscreteValuationRing.EqualCharacteristicStructure

/-!
# Laurent expansions in a prescribed uniformizer

The coefficient section of the completed valuation ring must come from the
given constant field. Choose that section before applying the power series
evaluation and surjectivity theorems. This makes extension to fractions
compatible with the original scalar action.
-/

@[expose] public section

namespace AlgebraicCurve.Place

open IsLocalRing Stacks.EppTheorem

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem expansion_of_complete {D : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] [IsAdicComplete (maximalIdeal D) D]
    (i : K →+* D) (e : K ≃+* IsLocalRing.ResidueField D) (base : ∀ c, residue D (i c) = e c)
    {t : D} (ht : Irreducible t) :
    ∃ r : D →+* PowerSeries K, r t = PowerSeries.X ∧ ∀ c, r (i c) = PowerSeries.C c := by
  let s := i.comp e.symm.toRingHom
  have section_eq : (residue D).comp s = RingHom.id _ := by
    ext x
    exact (base (e.symm x)).trans (e.apply_symm_apply x)
  obtain ⟨eval, param, coeff⟩ := exists_powerSeries_ringHom (maximalIdeal D) s t
    ((mem_maximalIdeal t).mpr ht.not_isUnit)
  have prime : Irreducible (PowerSeries.X : PowerSeries (IsLocalRing.ResidueField D)) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr PowerSeries.maximalIdeal_eq_span_X
  let iso := RingEquiv.ofBijective eval
    ⟨injective_of_map_irreducible_ne_zero eval prime (param.trans_ne ht.ne_zero),
      surjective_of_residue_comp_eq_id section_eq ht param coeff⟩
  let r := (PowerSeries.map e.symm.toRingHom).comp iso.symm.toRingHom
  have inverse (f) : r (eval f) = PowerSeries.map e.symm.toRingHom f :=
    congrArg (PowerSeries.map e.symm.toRingHom) (iso.symm_apply_apply f)
  refine ⟨r, ?_, fun c => ?_⟩
  · rw [← param, inverse, PowerSeries.map_X]
  · have eq : eval (PowerSeries.C (e c)) = i c :=
      (RingHom.congr_fun coeff (e c)).trans (congrArg i (e.symm_apply_apply c))
    rw [← eq, inverse, PowerSeries.map_C]
    exact congrArg PowerSeries.C (e.symm_apply_apply c)

private theorem expansion_of_degree_one (w : Place K F) (hw : w.deg = 1)
    {π : w.toValuationSubring} (prime : Irreducible π) :
    ∃ r : w.toValuationSubring →+* PowerSeries K, r π = PowerSeries.X ∧
      ∀ c, r (algebraMap K w.toValuationSubring c) = PowerSeries.C c := by
  let A := w.toValuationSubring
  let D := AdicCompletion (maximalIdeal A) A
  obtain ⟨domain, dvr, complete, uniformizer, _, _⟩ :=
    IsDiscreteValuationRing.adicCompletion_isDomain_isDiscreteValuationRing_isAdicComplete A π prime
  let j := algebraMap A D
  let e₀ := RingEquiv.ofBijective (algebraMap K w.ResidueField)
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hw)
  let e := e₀.trans (RingEquiv.ofBijective (IsLocalRing.ResidueField.map j)
    (AdicCompletion.residueField_map_bijective A))
  let i := j.comp (algebraMap K A)
  have square (c : K) : residue D (i c) = e c :=
    (IsLocalRing.ResidueField.map_residue j (algebraMap K A c)).symm
  obtain ⟨r, param, constants⟩ := expansion_of_complete i e square uniformizer
  exact ⟨r.comp j, param, constants⟩

private theorem unit_order {f : PowerSeries K} (h : IsUnit f) :
    (f : LaurentSeries K).order = 0 := by
  have lead : (f : LaurentSeries K).coeff 0 ≠ 0 := by
    rw [PowerSeries.coeff_coe, ite_eq_right (lt_irrefl (0 : ℤ)), Int.natAbs_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp h).ne_zero
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero lead) (le_of_not_gt ?_)
  intro neg
  have nz : (f : LaurentSeries K) ≠ 0 := (h.map (HahnSeries.ofPowerSeries ℤ K)).ne_zero
  apply (HahnSeries.coeff_order_eq_zero.not.mpr nz)
  rw [PowerSeries.coeff_coe, ite_eq_left neg]

private theorem parameter_prime (w : Place K F) (t : F) (ht : w.ord t = 1) :
    ∃ π : w.toValuationSubring, Irreducible π ∧ (π : F) = t := by
  have nz : t ≠ 0 := fun eq => zero_ne_one (by simpa only [eq, ord_zero] using ht)
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  obtain ⟨u, factor⟩ := w.exists_unit_mul_zpow nz ha
  rw [ht, zpow_one, mul_comm] at factor
  exact ⟨a * u.val, Associated.irreducible ⟨u, rfl⟩ ha, factor.symm⟩

theorem _root_.AlgebraicCurve.Place.exists_algHom_laurentSeries_of_deg_eq_one {K F : Type*} [Field
  K] [Field F] [Algebra K F] (w : Place K F) (hw : w.deg = 1)
    (t : F) (ht : w.ord t = 1) :
    ∃ φ : F →ₐ[K] LaurentSeries K,
      φ t = HahnSeries.single (1 : ℤ) (1 : K) ∧ ∀ x : F, (φ x).order = w.ord x := by
  obtain ⟨π, prime, eq⟩ := parameter_prime w t ht
  obtain ⟨r, param, constants⟩ := expansion_of_degree_one w hw prime
  let j := (HahnSeries.ofPowerSeries ℤ K).comp r
  have image : j π = HahnSeries.single (1 : ℤ) (1 : K) := by
    rw [show j π = HahnSeries.ofPowerSeries ℤ K (r π) from rfl, param,
      HahnSeries.ofPowerSeries_X]
  have injective := injective_of_map_irreducible_ne_zero j prime
    (image.trans_ne (HahnSeries.single_ne_zero one_ne_zero))
  let f : F →+* LaurentSeries K := IsFractionRing.lift injective
  have extendsRing (x : w.toValuationSubring) : f (x : F) = j x :=
    IsFractionRing.lift_algebraMap injective x
  have scalar (c : K) : f (algebraMap K F c) = algebraMap K (LaurentSeries K) c := by
    rw [← w.coe_algebraMap c, extendsRing]
    unfold j
    rw [RingHom.comp_apply, constants, HahnSeries.ofPowerSeries_C,
      ModularCurve.algebraMap_laurentSeries_eq_single, HahnSeries.C_apply]
  refine ⟨{ f with commutes' := scalar }, ?_, fun x => ?_⟩
  · exact (congrArg f eq.symm).trans ((extendsRing π).trans image)
  · change (f x).order = _
    by_cases nz : x = 0
    · rw [nz, map_zero, HahnSeries.order_zero, w.ord_zero]
    obtain ⟨u, factor⟩ := w.exists_unit_mul_zpow nz prime
    have transport := congrArg f factor
    rw [map_mul, map_zpow₀, extendsRing, extendsRing, image, ← RatFunc.single_zpow] at transport
    rw [transport, HahnSeries.order_mul (u.isUnit.map j).ne_zero
      (HahnSeries.single_ne_zero one_ne_zero), HahnSeries.order_single one_ne_zero,
      show (j u.val).order = 0 from unit_order (u.isUnit.map r), zero_add]

/-- A place of degree one admits an order-preserving embedding into Laurent series. -/
theorem exists_algHom_laurentSeries_order_eq_ord
    {K F : Type*} [Field K] [Field F] [Algebra K F] (w : Place K F) (hw : w.deg = 1) :
    ∃ φ : F →ₐ[K] LaurentSeries K, ∀ x : F, (φ x).order = w.ord x := by
  obtain ⟨t, ht⟩ := w.exists_ord_eq_one
  obtain ⟨φ, _, hφ⟩ := w.exists_algHom_laurentSeries_of_deg_eq_one hw t ht
  exact ⟨φ, hφ⟩

end AlgebraicCurve.Place
