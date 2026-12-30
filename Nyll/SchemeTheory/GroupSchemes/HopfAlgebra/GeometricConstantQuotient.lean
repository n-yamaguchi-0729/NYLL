/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.HenselianPerfectConstantQuotient
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.ConstantQuotientFiniteFlat

/-!
# A finite flat constant quotient from geometric labels

Surjectivity is required only on geometric special points. A rational
preimage of each label over the base residue field is unnecessary, as
each coordinate idempotent can be tested after extension of that field.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory WithConv IsLocalRing
open scoped FiniteGroupFunctions

namespace HopfAlgebra

universe u

variable {R H G : Type u} [CommRing R] [IsDomain R] [CommRing H]
variable [HopfAlgebra R H] [Module.Finite R H] [Module.Flat R H]
variable [Fintype G] [Group G]

private local instance constantFunctionsCoalgebraStruct (S : Type u) [CommRing S] :
    CoalgebraStruct S (G → S) := (FiniteGroupFunctions.instBialgebra S G).toCoalgebraStruct

omit [Fintype G] in
/-- Surjectivity on geometric labels ensures a finite, faithfully flat
morphism to the original constant scheme. -/
theorem spec_constantQuotient_of_geometricLabels [Finite G] {L : Type u} [Field L] [Algebra R L]
    (χ : WithConv (H →ₐ[R] L) →* G) (hs : Function.Surjective χ)
    (q : (G → R) →ₐ[R] H)
    (hq : ∀ (x : WithConv (H →ₐ[R] L)) (a : G → R), x (q a) = algebraMap R L (a (χ x))) :
    let π := Spec.map (CommRingCat.ofHom q.toRingHom)
    IsFinite π ∧ Flat π ∧ Surjective π := by
  intro π
  let : Fintype G := Fintype.ofFinite G
  classical
  have hi : Function.Injective q := by
    apply (injective_iff_map_eq_zero q).mpr
    intro a ha
    funext z
    obtain ⟨x, rfl⟩ := hs z
    let b : G → R := Pi.single (χ x) 1
    have hb : q b ≠ 0 := by
      intro hz
      have h := hq x b
      rw [hz, map_zero, show b (χ x) = 1 from Pi.single_eq_same _ _, map_one] at h
      exact zero_ne_one h
    have hab : a * b = (a (χ x)) • b := by
      funext y
      by_cases h : y = χ x
      · subst y
        simp only [Pi.mul_apply, Pi.smul_apply, b, Pi.single_eq_same, smul_eq_mul]
      · simp only [Pi.mul_apply, Pi.smul_apply, b, Pi.single_eq_of_ne h, mul_zero, smul_zero]
    have hz : (a (χ x)) • q b = 0 := by
      rw [← map_smul q, ← hab, map_mul, ha, zero_mul]
    exact (smul_eq_zero.mp hz).resolve_right hb
  let A := G → R
  let : Algebra A H := q.toRingHom.toAlgebra
  have : IsScalarTower R A H := IsScalarTower.of_algHom q
  have hfin : q.toRingHom.Finite := by
    change (algebraMap A H).Finite
    exact RingHom.finite_algebraMap.mpr (Module.Finite.of_restrictScalars_finite R A H)
  have hflat : q.toRingHom.Flat := by
    change (algebraMap A H).Flat
    exact RingHom.flat_algebraMap_iff.mpr
      (Algebra.FormallyUnramified.flat_of_restrictScalars R A H)
  exact ⟨(IsFinite.SpecMap_iff _).mpr hfin,
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hflat,
    ⟨hfin.to_isIntegral.comap_surjective hi⟩⟩

variable [HenselianLocalRing R] [PerfectField (ResidueField R)]
variable {Ω : Type u} [Field Ω] (V : ValuationSubring Ω)
variable [Algebra R Ω] [Algebra R V] [IsScalarTower R V Ω]
variable [Algebra R (ResidueField V)] [IsScalarTower R V (ResidueField V)]
variable [Algebra (ResidueField R) (ResidueField V)]
variable [IsScalarTower R (ResidueField R) (ResidueField V)]
variable [IsSepClosed (ResidueField V)] [IsGalois (ResidueField R) (ResidueField V)]

local notation "κ" => ResidueField V

/-- The lifted quotient is finite flat and surjective and agrees on both
geometric fibres with the label determined by valuation reduction. -/
theorem exists_finiteFlatConstantQuotient_of_invariant (χ : WithConv (H →ₐ[R] κ) →* G)
    (hs : Function.Surjective χ)
    (hχ : ∀ (σ : κ ≃ₐ[ResidueField R] κ) (x : H →ₐ[R] κ),
      χ (toConv ((σ.restrictScalars R).toAlgHom.comp x)) = χ (toConv x)) :
    ∃ q : (G → R) →ₐc[R] H,
      (∀ (x : WithConv (H →ₐ[R] κ)) (a : G → R), x (q a) = algebraMap R κ (a (χ x))) ∧
      (∀ x : WithConv (H →ₐ[R] Ω), x.ofConv.comp q.toAlgHom =
        FiniteGroupFunctions.evalHom (S := Ω) R G (χ (valuationPointReduction V x))) ∧
      let π := Spec.map (CommRingCat.ofHom q.toAlgHom.toRingHom)
      IsFinite π ∧ Flat π ∧ Surjective π := by
  obtain ⟨q, hq⟩ := exists_henselianConstantQuotient_of_invariant χ hχ
  exact ⟨q, hq, constantQuotient_generic_eq_reduction V χ q.toAlgHom hq,
    spec_constantQuotient_of_geometricLabels χ hs q.toAlgHom hq⟩

end HopfAlgebra
