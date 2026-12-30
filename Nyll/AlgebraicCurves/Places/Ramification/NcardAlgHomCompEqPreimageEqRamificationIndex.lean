/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.CardFiberOverMulRamificationIndexMulInertiaDeg
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental

import Mathlib.FieldTheory.AlgebraicClosure
import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegAlongComp
import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.NatCardAlgHomComapEqRamificationIdxMulInertiaDeg
import StacksFrontier.RingTheory.DiscreteValuationRing.RamificationIndex

/-!
# Embeddings over a prescribed place

The relative algebraic closure contains the images of all finite extensions.
There the valuation-subring embedding formula applies. We compare its local
index with the order of a uniformizer to recover the place invariant.
-/

@[expose] public section

open AlgebraicCurve IsLocalRing

namespace AlgebraicCurve.Place

private theorem local_index {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra.IsIntegral F L] (q : Place K L) :
    let : Algebra (q.restrict F).toValuationSubring q.toValuationSubring :=
      (restrictInclusion F q).toAlgebra
    (maximalIdeal q.toValuationSubring).ramificationIdx
      (q.restrict F).toValuationSubring = q.ramificationIndex F := by
  intro alg
  let C := (q.restrict F).toValuationSubring
  let B := q.toValuationSubring
  have : FaithfulSMul C B := inclusion_faithful (F := F) q
  obtain ⟨π, hp⟩ := IsDiscreteValuationRing.exists_irreducible C
  obtain ⟨ρ, hr⟩ := IsDiscreteValuationRing.exists_irreducible B
  have nz := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C B)).mpr hp.ne_zero
  obtain ⟨n, u, factor⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nz hr
  have idx := Stacks.DiscreteValuationRing.Ramification.addVal_algebraMap_eq_ramificationIdx
    C B π hp
  rw [IsDiscreteValuationRing.addVal_def _ u hr n factor,
    Stacks.DiscreteValuationRing.Ramification.ramificationIdx_def] at idx
  have order := q.ord_restrict (F := F) (π : F)
  rw [(q.restrict F).ord_coe_irreducible hp, mul_one] at order
  change q.ord ((algebraMap C B π : B) : L) = _ at order
  rw [factor] at order
  have exponent := q.ord_unit_smul_zpow u hr (n : ℤ)
  rw [zpow_natCast] at exponent
  have val : n = q.ramificationIndex F := by
    exact_mod_cast exponent.symm.trans order
  have eq : n = (maximalIdeal B).ramificationIdx C := by exact_mod_cast idx
  exact eq.symm.trans val

/-- Local embedding multiplicity over an algebraic closure. -/
theorem count_over_closure
    {K F L Ω : Type*} [Field K] [Field F] [Field L] [Field Ω]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [FiniteDimensional F L] [Algebra.IsSeparable F L]
    [Algebra F Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω]
    (q : Place K L) (A : ValuationSubring Ω)
    (base : A.comap (algebraMap F Ω) = (q.restrict F).toValuationSubring) :
    Nat.card {τ : L →ₐ[F] Ω // A.comap τ.toRingHom = q.toValuationSubring} =
      q.ramificationIndex F * q.inertiaDeg F := by
  let C := (q.restrict F).toValuationSubring
  let B := q.toValuationSubring
  have src := (ValuationSubring.DVR.over_iff_comap_eq C A).mpr base
  have dst := (ValuationSubring.DVR.over_iff_comap_eq C B).mpr rfl
  have count := (ValuationSubring.natCard_algHom_comap_eq_ramificationIdx_mul_inertiaDeg
    (C := C) F A src.mem (fun c => A.coe_mem_nonunits_iff.symm.trans (src.nonunit_iff c))
    L B dst.mem (fun c => B.coe_mem_nonunits_iff.symm.trans (dst.nonunit_iff c))).2
  exact count.trans (congrArg₂ (· *
    ·) (local_index (F := F) q) (inertia_at_maximalIdeal (F := F) q))

end AlgebraicCurve.Place

theorem _root_.AlgebraicCurve.Place.ncard_algHom_comp_eq_preimage_eq_ramificationIndexAlong
    (K F F' : Type*) [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] [IsCurveOver K F']
    (_hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ)
    (E : Type*) [Field E] [Algebra K E] [IsAlgClosed E]
    (A : ValuationSubring E) (e : F →ₐ[K] E) (v₀ : Place K F)
    (hev₀ : ∀ f : F, f ∈ v₀.toValuationSubring ↔ e f ∈ A)
    (q : Place K F') (hq : q.restrictAlong φ hφ = v₀) :
    Set.ncard {σ : F' →ₐ[K] E | σ.comp φ = e ∧
        ∀ g : F', g ∈ q.toValuationSubring ↔ σ g ∈ A} =
      q.ramificationIndexAlong φ := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : FiniteDimensional F F' := hfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_integral F F'
  let : Algebra F E := algebraAlong e
  have : IsScalarTower K F E := isScalarTower_along e
  let L := algebraicClosure F E
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let V := A.comap L.val.toRingHom
  have base : V.comap (algebraMap F L) = (q.restrict F).toValuationSubring := by
    rw [show q.restrict F = v₀ from hq]
    exact SetLike.ext fun x => (hev₀ x).symm
  let T := {τ : F' →ₐ[F] L // V.comap τ.toRingHom = q.toValuationSubring}
  let S := {σ : F' →ₐ[K] E | σ.comp φ = e ∧ ∀ g : F', g ∈ q.toValuationSubring ↔ σ g ∈ A}
  let forget : T → S := fun τ =>
    ⟨(L.val.comp τ.val).restrictScalars K, by
      constructor
      · ext x
        change L.val (τ.val (algebraMap F F' x)) = algebraMap F E x
        rw [τ.val.commutes, L.val.commutes]
      · intro g
        exact (SetLike.ext_iff.mp τ.property g).symm⟩
  have bijective : Function.Bijective forget := by
    constructor
    · intro a b eq
      apply Subtype.ext
      exact AlgHom.ext fun y => L.val.injective (congrArg (fun h : S => h.val y) eq)
    · rintro ⟨σ, extendsBase, induces⟩
      let f : F' →ₐ[F] E := { σ.toRingHom with
        commutes' := fun a => DFunLike.congr_fun extendsBase a }
      let lift : F' →ₐ[F] L := f.codRestrict L.toSubalgebra fun y =>
        mem_algebraicClosure_iff.mpr ((IsIntegral.of_finite F y).isAlgebraic.algHom f)
      have comap : V.comap lift.toRingHom = q.toValuationSubring :=
        SetLike.ext fun y => (induces y).symm
      exact ⟨⟨lift, comap⟩, Subtype.ext (AlgHom.ext fun _ => rfl)⟩
  change S.ncard = q.ramificationIndex F
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective forget bijective)]
  exact (Place.count_over_closure q V base).trans (by
    rw [q.inertiaDeg_eq_one_of_deg_eq_one (F := F) (IsCurveOver.deg_eq_one_of_isAlgClosed q),
      mul_one])

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
  AlgebraicCurve.RationalFunctionField.instNontrivialInftyValueGroup
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint
