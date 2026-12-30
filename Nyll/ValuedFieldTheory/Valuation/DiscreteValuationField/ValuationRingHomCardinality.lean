/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Ramification.NatCardAlgHomComapEqRamificationIdxMulInertiaDeg
public import Nyll.SchemeTheory.RingTheory.Dimension.LocalLengthRamificationFormula
import Mathlib.RingTheory.Localization.FractionRing

/-! # Counting homomorphisms into a valuation ring by the length of the closed fiber -/

@[expose] public section

namespace IsLocalRing

/-- The homomorphisms over the base ring are counted by the length of the closed fiber. -/
theorem
  finite_and_natCard_ringHom_valuationSubring_eq_length_quotient_map_maximalIdeal
    {C : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K : Type*) [Field K] [Algebra C K] [IsFractionRing C K]
    {L : Type*} [Field L] [IsAlgClosed L] [Algebra C L] [Algebra K L] [IsScalarTower C K L]
      [Algebra.IsAlgebraic K L]
    (A : ValuationSubring L) (hCA : ∀ c : C, algebraMap C L c ∈ A)
    (hCAmax : ∀ c : C, (⟨algebraMap C L c, hCA c⟩ : ↥A) ∈ maximalIdeal ↥A ↔ c ∈ maximalIdeal C)
    {D : Type*} [CommRing D] [IsDomain D] [IsLocalRing D] [IsNoetherianRing D] [Algebra C D]
    (hDmax : ∀ c : C, algebraMap C D c ∈ maximalIdeal D ↔ c ∈ maximalIdeal C)
    (hDres : ∀ d : D, ∃ c : C, d - algebraMap C D c ∈ maximalIdeal D)
    (hDdim : Ring.DimensionLEOne D) (hDnf : maximalIdeal D ≠ ⊥)
    (κ : Type*) [Field κ] [Algebra D κ] [IsFractionRing D κ] [Algebra C κ] [IsScalarTower C D κ]
    [Algebra K κ] [IsScalarTower C K κ] [FiniteDimensional K κ] [Algebra.IsSeparable K κ] :
    Finite {φ : D →+* ↥A // ∀ c : C, φ (algebraMap C D c) = ⟨algebraMap C L c, hCA c⟩} ∧
    (Nat.card {φ : D →+* ↥A // ∀ c : C, φ (algebraMap C D c) = ⟨algebraMap C L c, hCA c⟩} : ℕ∞) =
      Module.length D (D ⧸ (maximalIdeal C).map (algebraMap C D)) := by
  classical
  let : Ring.DimensionLEOne D := hDdim
  obtain ⟨hBfin, hlen⟩ :=
    IsLocalRing.length_quotient_map_maximalIdeal_eq_finsum_ramificationIdx_mul_inertiaDeg
      (C := C) K (D := D) hDmax hDres hDdim hDnf κ
  let S : Set (ValuationSubring κ) := {B | (∀ c : C, algebraMap C κ c ∈ B) ∧
    (∀ d : D, algebraMap D κ d ∈ B) ∧ ∀ c : C, algebraMap C κ c ∈ B.nonunits ↔ c ∈ maximalIdeal C}
  let I := ↥S
  let Embedding (B : I) := {σ : κ →ₐ[K] L // A.comap σ.toRingHom = B.val}
  let T := {φ : D →+* ↥A // ∀ c : C, φ (algebraMap C D c) = ⟨algebraMap C L c, hCA c⟩}
  have hOver : ValuationSubring.DVR.Over C A :=
    ⟨hCA, fun c ↦ A.coe_mem_nonunits_iff.trans (hCAmax c)⟩
  let restrict (p : Σ B : I, Embedding B) : T :=
    let σ := p.2.val
    let hMem (d : D) : σ (algebraMap D κ d) ∈ A :=
      (show algebraMap D κ d ∈ A.comap σ.toRingHom from p.2.property.symm ▸ p.1.property.2.1 d)
    ⟨(σ.toRingHom.comp (algebraMap D κ)).codRestrict A hMem, fun c ↦ Subtype.ext (by
      change σ (algebraMap D κ (algebraMap C D c)) = algebraMap C L c
      rw [← IsScalarTower.algebraMap_apply C D κ]
      exact (σ.restrictScalars C).commutes c)⟩
  have hRestrict : Function.Bijective restrict := by
    constructor
    · rintro ⟨B, σ, hσ⟩ ⟨B', σ', hσ'⟩ he
      have hEq : σ = σ' := by
        apply AlgHom.toRingHom_injective
        apply IsFractionRing.ringHom_ext (A := D) (K := κ)
        intro d
        exact congrArg (fun φ : T ↦ (φ.val d : L)) he
      subst σ'
      have hB : B = B' := Subtype.ext (hσ.symm.trans hσ')
      subst B'
      rfl
    · intro φ
      let g : D →ₐ[C] L :=
        { A.subtype.comp φ.val with
          commutes' := fun c ↦ congrArg (fun x : A ↦ (x : L)) (φ.property c) }
      have hg : Function.Injective g := by
        change Function.Injective g.toRingHom
        rw [RingHom.injective_iff_ker_eq_bot]
        by_contra hk
        have hm : RingHom.ker g.toRingHom = maximalIdeal D :=
          IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime hk
            (RingHom.ker_isPrime _))
        obtain ⟨c, hc, hc0⟩ :=
          (Submodule.ne_bot_iff (maximalIdeal C)).mp (IsDiscreteValuationRing.not_a_field C)
        have hz : g (algebraMap C D c) = 0 := RingHom.mem_ker.mp (hm.symm ▸ (hDmax c).mpr hc)
        have : FaithfulSMul C L := FaithfulSMul.trans C K L
        exact hc0 (FaithfulSMul.algebraMap_injective C L ((g.commutes c).symm.trans
          (hz.trans (map_zero _).symm)))
      let lift : κ →ₐ[C] L := IsFractionRing.liftAlgHom (g := g) hg
      have hlift (d : D) : lift (algebraMap D κ d) = (φ.val d : L) :=
        IsFractionRing.lift_algebraMap hg d
      have htower : lift.toRingHom.comp (algebraMap K κ) = algebraMap K L := by
        apply IsFractionRing.ringHom_ext (A := C) (K := K)
        intro c
        change lift (algebraMap K κ (algebraMap C K c)) = algebraMap K L (algebraMap C K c)
        rw [← IsScalarTower.algebraMap_apply C K κ, lift.commutes,
          IsScalarTower.algebraMap_apply C K L]
      let σ : κ →ₐ[K] L :=
        { lift.toRingHom with commutes' := RingHom.congr_fun htower }
      have hBOver := hOver.comap σ.toRingHom (fun c ↦ lift.commutes c)
      let B : I := ⟨A.comap σ.toRingHom, hBOver.mem,
        fun d ↦ show lift (algebraMap D κ d) ∈ A from (hlift d).symm ▸ (φ.val d).property,
        hBOver.nonunit_iff⟩
      exact ⟨⟨B, σ, rfl⟩, Subtype.ext (RingHom.ext fun d ↦ Subtype.ext (hlift d))⟩
  let partition := (Equiv.ofBijective restrict hRestrict).symm
  let : Finite I := (hBfin.subset (show S ⊆ _ from fun _ h ↦ h.2.1)).to_subtype
  let : Fintype I := Fintype.ofFinite I
  have hCount (B : I) :=
    ValuationSubring.natCard_algHom_comap_eq_ramificationIdx_mul_inertiaDeg K A hCA hCAmax
      κ B.val B.property.1 (fun c ↦ (B.val.coe_mem_nonunits_iff.symm).trans (B.property.2.2 c))
  let : ∀ B : I, Finite (Embedding B) := fun B ↦ (hCount B).1
  refine ⟨Finite.of_equiv _ partition.symm, ?_⟩
  rw [Nat.card_congr partition, Nat.card_sigma, hlen, finsum_eq_sum_of_fintype, Nat.cast_sum]
  exact Finset.sum_congr rfl fun B _ ↦ congrArg (fun n : ℕ ↦ (n : ℕ∞)) (hCount B).2

end IsLocalRing
