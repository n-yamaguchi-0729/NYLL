/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedEdge
public import Nyll.EtaleHomotopy.Site.DerivedConnecting

/-!
# The derived exact couple

All three exactness conditions are proved by chasing representatives.
The page of the derived couple is the homology of the given page.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

open HomologicalComplex

noncomputable section

variable {r : ℤ} (C : ExactCouple.{u} r) {x y z : Grade}

theorem derived_ij (h : lower x = y) (a : C.derivedD y) :
    C.derivedJ y a = 0 ↔ ∃ b, C.derivedI h b = a := by
  constructor
  · obtain ⟨w, rfl⟩ := C.toDerivedD_surjective y a
    rw [derivedJ_toDerivedD, boundary_iff _ (next_prev r y), iCycles_liftJ]
    rintro ⟨v, hv⟩
    have hw : C.j y (w - C.k (next_prev r y) v) = 0 := by
      rw [map_sub, ← hv]
      exact sub_self _
    obtain ⟨b, hb⟩ := (C.ij h _).mp hw
    refine ⟨C.toDerivedD x b, ?_⟩
    have hk : C.toDerivedD y (C.k (next_prev r y) v) = 0 :=
      (C.toDerivedD_eq_zero rfl _).mpr (C.i_k _ _ _)
    rw [derivedI_toDerivedD, hb, map_sub, hk, sub_zero]
  · rintro ⟨b, rfl⟩
    obtain ⟨u, rfl⟩ := C.toDerivedD_surjective x b
    rw [derivedI_toDerivedD, derivedJ_toDerivedD, boundary_iff _ (next_prev r y),
      iCycles_liftJ, C.j_i]
    exact ⟨0, map_zero _⟩

theorem derived_jk (h : next (r + 1) x = y) (a : C.page.homology x) :
    C.derivedK h a = 0 ↔ ∃ b, C.derivedJ x b = a := by
  constructor
  · obtain ⟨w, rfl⟩ := C.homologyπ_surjective x a
    rw [derivedK_homologyπ]
    intro hw
    have hk : C.k (next_lower h) (C.page.iCycles x w) = 0 := by
      rw [← fromDerivedD_liftK C h, hw, map_zero]
    obtain ⟨b, hb⟩ := (C.jk _ _).mp hk
    refine ⟨C.toDerivedD x b, ?_⟩
    rw [derivedJ_toDerivedD]
    congr 1
    apply (AddCommGrpCat.mono_iff_injective (C.page.iCycles x)).mp inferInstance
    rw [iCycles_liftJ, hb]
  · rintro ⟨b, rfl⟩
    obtain ⟨u, rfl⟩ := C.toDerivedD_surjective x b
    rw [derivedJ_toDerivedD, derivedK_homologyπ]
    apply C.fromDerivedD_injective
    rw [fromDerivedD_liftK, iCycles_liftJ, C.k_j, map_zero]

theorem derived_ki (h : next (r + 1) x = y) (g : lower y = z) (a : C.derivedD y) :
    C.derivedI g a = 0 ↔ ∃ b, C.derivedK h b = a := by
  constructor
  · intro ha
    have hi : C.i (congrArg lower g) (C.fromDerivedD y a) = 0 := by
      rw [← fromDerivedD_derivedI C g, ha, map_zero]
    obtain ⟨v, hv⟩ := (C.ki (next_lower h) _ _).mp hi
    have hj : C.δ (next_lower h) v = 0 := by
      change C.j _ (C.k _ v) = 0
      rw [hv]
      exact (C.ij (x := y) rfl _).mpr a.property
    obtain ⟨b, hb⟩ := (C.cycle_iff _ _).mp hj
    refine ⟨C.page.homologyπ x b, ?_⟩
    apply C.fromDerivedD_injective
    rw [derivedK_homologyπ, fromDerivedD_liftK, hb, hv]
  · rintro ⟨b, rfl⟩
    obtain ⟨u, rfl⟩ := C.homologyπ_surjective x b
    apply C.fromDerivedD_injective
    rw [fromDerivedD_derivedI, derivedK_homologyπ, fromDerivedD_liftK, C.i_k, map_zero]

/-- The exact couple on the next page. -/
def derived : ExactCouple.{u} (r + 1) where
  D := C.derivedD
  E := fun x ↦ C.page.homology x
  i := C.derivedI
  j := C.derivedJ
  k := C.derivedK
  ij := C.derived_ij
  jk := C.derived_jk
  ki := C.derived_ki

end

end ExactCouple

end EtaleHomotopy
