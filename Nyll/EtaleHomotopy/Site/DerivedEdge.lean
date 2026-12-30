/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedInternal

/-!
# The edge map of a derived couple

The map from the internal groups lands in cycles and becomes independent
of the chosen preimage on passing to homology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

open HomologicalComplex

noncomputable section

variable {r : ℤ} (C : ExactCouple.{u} r) {x y z : Grade}

/-- The horizontal map of the original couple, viewed as a map to cycles. -/
def liftJ (x : Grade) : C.D x →+ C.page.cycles x :=
  (C.page.liftCycles (i := x) (AddCommGrpCat.ofHom (C.j x)) (next r x)
    (ComplexShape.next_eq' _ (show next r x = next r x from rfl)) (by
      rw [C.page_d rfl]
      apply ConcreteCategory.hom_ext
      intro a
      change C.j (next r x) (C.k rfl (C.j x a)) = 0
      rw [C.k_j, map_zero])).hom

theorem iCycles_liftJ (x : Grade) (a : C.D x) :
    C.page.iCycles x (C.liftJ x a) = C.j x a := by
  unfold liftJ
  exact ConcreteCategory.congr_hom (C.page.liftCycles_i _ _ _ _) a

/-- A representative of the image on the next page. -/
abbrev edgeClass (x : Grade) : C.D x →+ C.page.homology x :=
  (C.page.homologyπ x).hom.comp (C.liftJ x)

theorem edgeClass_zero (x : Grade) (a : C.D x) (ha : C.toDerivedD x a = 0) :
    C.edgeClass x a = 0 := by
  obtain ⟨b, rfl⟩ := (C.ki (next_prev r x) rfl a).mp ((C.toDerivedD_eq_zero rfl a).mp ha)
  apply (C.boundary_iff (next_prev r x) _).mpr
  exact ⟨b, (C.iCycles_liftJ _ _).symm⟩

/-- The map from the image of the internal map to page homology. -/
def derivedJ (x : Grade) : C.derivedD x →+ C.page.homology x :=
  descend _ (C.toDerivedD_surjective x) _ (C.edgeClass_zero x)

theorem derivedJ_toDerivedD (a : C.D x) :
    C.derivedJ x (C.toDerivedD x a) = C.page.homologyπ x (C.liftJ x a) :=
  descend_apply _ (C.toDerivedD_surjective x) _ (C.edgeClass_zero x) a

end

end ExactCouple

end EtaleHomotopy
