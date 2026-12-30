/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselizationUniversal
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkPuncture
public import StacksFrontier.RingTheory.Henselian.HenselizationQuotientIndependentUniverses
public import Mathlib.RingTheory.LocalRing.Quotient
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete
import StacksFrontier.RingTheory.Henselian.Criteria

/-!
# Quotients of the actual ordinary henselization

If a quotient of a local ring is already henselian, its canonical map
to the corresponding quotient of the constructed ordinary henselization
is an isomorphism. Stacks compares the quotient of
the pointed colimit with the henselian quotient viewed as its own
henselization.

This is a finite-level ingredient for comparing the original adic
completion with the completion of its henselization. It does not assert
Artin approximation or the regularity of a completion map.
-/

@[expose] public section

noncomputable section

universe u

namespace EtaleFundamentalGroups.StrictHenselian

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- A quotient that is already henselian is unchanged by first taking
the actual ordinary henselization of the original local ring. -/
theorem ordinaryHenselization_quotientMap_bijective
    (I : Ideal R) [HenselianLocalRing (R ⧸ I)] :
    Function.Bijective
      (Ideal.quotientMap (I.map (ordinaryHenselizationMap R))
        (ordinaryHenselizationMap R) Ideal.le_comap_map) := by
  have : IsLocalRing.IsHenselization (R ⧸ I) (IsLocalRing.ResidueField (R ⧸ I)) (R ⧸ I) :=
    IsLocalRing.IsHenselization.of_ind_etale.{u, u, u} inferInstance
      ((CommAlgCat.etale (R ⧸ I)).le_ind _ (show Algebra.Etale (R ⧸ I) (R ⧸ I) from inferInstance))
      ⟨RingEquiv.refl _, fun _ => rfl⟩
  have hsurj : Function.Surjective (algebraMap R (R ⧸ I)) := Ideal.Quotient.mk_surjective
  have h := IsLocalRing.IsHenselization.exists_ringEquiv_quotient_algebraMap_of_isHenselization
    (R := R) (Rh := ordinaryHenselization R) (A := R ⧸ I) hsurj (R ⧸ I)
  have hk : RingHom.ker (algebraMap R (R ⧸ I)) = I := Ideal.mk_ker
  rw [hk] at h
  obtain ⟨e, he⟩ := h
  have heq : Ideal.quotientMap (I.map (ordinaryHenselizationMap R))
      (ordinaryHenselizationMap R) Ideal.le_comap_map = e.symm.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    apply RingHom.ext
    intro a
    exact (e.symm_apply_eq.mpr (he a).symm).symm
  rw [heq]
  exact e.symm.bijective

/-- The canonical quotient comparison with its literal original map. -/
def ordinaryHenselizationQuotientEquiv
    (I : Ideal R) [HenselianLocalRing (R ⧸ I)] :
    R ⧸ I ≃+* ordinaryHenselization R ⧸ I.map (ordinaryHenselizationMap R) :=
  RingEquiv.ofBijective
    (Ideal.quotientMap (I.map (ordinaryHenselizationMap R))
      (ordinaryHenselizationMap R) Ideal.le_comap_map)
    (ordinaryHenselization_quotientMap_bijective R I)

/-- The finite-level isomorphism preserves the original quotient maps. -/
theorem ordinaryHenselizationQuotientEquiv_mk
    (I : Ideal R) [HenselianLocalRing (R ⧸ I)] (a : R) :
    ordinaryHenselizationQuotientEquiv R I (Ideal.Quotient.mk I a) =
      Ideal.Quotient.mk (I.map (ordinaryHenselizationMap R))
        (ordinaryHenselizationMap R a) :=
  rfl

/-- Positive power quotients are complete for their nilpotent maximal ideal. -/
theorem henselianLocalRing_quotient_maximalIdeal_pow (n : ℕ) :
    HenselianLocalRing (R ⧸ IsLocalRing.maximalIdeal R ^ (n + 1)) := by
  let I : Ideal R := IsLocalRing.maximalIdeal R ^ (n + 1)
  let Q := R ⧸ I
  have hI : I ≠ ⊤ := by
    intro h
    rcases Ideal.pow_eq_top_iff.mp h with hmax | hn
    · exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top hmax
    · exact Nat.succ_ne_zero n hn
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hpow : IsLocalRing.maximalIdeal Q ^ (n + 1) = ⊥ := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  have : IsAdicComplete (IsLocalRing.maximalIdeal Q) Q :=
    IsAdicComplete.of_isNilpotent _ ⟨n + 1, hpow⟩
  exact henselianLocalRing_of_isAdicComplete_maximalIdeal Q

end EtaleFundamentalGroups.StrictHenselian
