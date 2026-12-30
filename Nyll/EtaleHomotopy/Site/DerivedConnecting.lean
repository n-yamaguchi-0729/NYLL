/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedInternal

/-!
# The connecting map of a derived couple

On cycles, the original connecting map takes values in the image
defining the derived internal group. Since it annihilates boundaries,
it descends to page homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

open HomologicalComplex

noncomputable section

variable {r : ℤ} (C : ExactCouple.{u} r) {x y z : Grade}

/-- Restriction of the connecting map to cycles. -/
def liftK (h : next (r + 1) x = y) : C.page.cycles x →+ C.derivedD y :=
  ((C.k (next_lower h)).comp (C.page.iCycles x).hom).codRestrict
    (C.i (x := y) rfl).range (fun z ↦ by
      apply (C.ij (x := y) rfl _).mp
      apply (C.cycle_iff (next_lower h) _).mpr
      exact ⟨z, rfl⟩)

theorem fromDerivedD_liftK (h : next (r + 1) x = y) (a : C.page.cycles x) :
    C.fromDerivedD y (C.liftK h a) = C.k (next_lower h) (C.page.iCycles x a) := rfl

theorem liftK_zero (h : next (r + 1) x = y) (z : C.page.cycles x)
    (hz : C.page.homologyπ x z = 0) : C.liftK h z = 0 := by
  obtain ⟨a, ha⟩ := (C.boundary_iff (next_prev r x) z).mp hz
  apply C.fromDerivedD_injective
  rw [fromDerivedD_liftK, ← ha, map_zero]
  exact C.k_j _ _

theorem homologyπ_surjective (x : Grade) : Function.Surjective (C.page.homologyπ x) :=
  (AddCommGrpCat.epi_iff_surjective _).mp inferInstance

/-- The connecting map from the homology of the page. -/
def derivedK (h : next (r + 1) x = y) : C.page.homology x →+ C.derivedD y :=
  descend _ (C.homologyπ_surjective x) _ (C.liftK_zero h)

theorem derivedK_homologyπ (h : next (r + 1) x = y) (a : C.page.cycles x) :
    C.derivedK h (C.page.homologyπ x a) = C.liftK h a :=
  descend_apply _ (C.homologyπ_surjective x) _ (C.liftK_zero h) a

end

end ExactCouple

end EtaleHomotopy
