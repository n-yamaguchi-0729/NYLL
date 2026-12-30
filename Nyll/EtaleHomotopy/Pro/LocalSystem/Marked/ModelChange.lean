/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.HomotopyModelMap

/-!
# Comparing two representatives of a marked system

The change of model is characterized on the common fiber. In particular,
one can compute the transition by using any actual pointed map which
represents a morphism in the homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.LocalSystem.Homotopy.Model

variable {M : AddCommGrpCat.{u}} {q : ℕ} {T : HoPointedSSet.{u}} {X Y : PointedSSet.{u}}
  {a b : Model M q T}

/-- The object of the localization fixes the underlying simplicial model. -/
theorem exists_data (h : X.right.IsPreconnected) (a : Model M q (pointedHomotopyType.obj X)) :
    ∃ d, a = mk X h rfl d := by
  obtain ⟨Y, c, e, d⟩ := a
  have eq : Y = X := (Localization.Construction.objEquiv pointedWeakEquivalences).injective
    (by rw [Localization.Construction.objEquiv_apply,
      Localization.Construction.objEquiv_apply]; exact e)
  subst Y
  exact ⟨d, rfl⟩

/-- The canonical isomorphism between two groups describing the same fiber. -/
def changeIso (h : a.includeValue 0 = b.includeValue 0) : a.group ≅ b.group where
  hom := map (f := 𝟙 T) ((action_id _).trans h)
  inv := map (f := 𝟙 T) ((action_id _).trans h.symm)
  hom_inv_id := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ a.includeValue_injective ?_
    rw [ConcreteCategory.comp_apply, ← map_spec, ← map_spec, action_id, action_id]
    rfl
  inv_hom_id := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ b.includeValue_injective ?_
    rw [ConcreteCategory.comp_apply, ← map_spec, ← map_spec, action_id, action_id]
    rfl

theorem changeIso_spec (h : a.includeValue 0 = b.includeValue 0) (x : a.group) :
    b.includeValue ((changeIso h).hom x) = a.includeValue x :=
  (map_spec (f := 𝟙 T) ((action_id _).trans h) x).symm.trans (action_id _)

/-- The concrete system on a pointed source represents the abstract pullback. -/
theorem includeValue_pull (f : X ⟶ Y) (c : X.right.IsPreconnected)
    (d : Y.right.IsPreconnected) (a : BasedClass M q Y) (x : a.group) :
    action (pointedHomotopyType.map f) ((mk Y d rfl a).includeValue x) =
      (mk X c rfl (a.pull f)).includeValue (a.system.pullCohomology q f.right x) := by
  erw [includeValue_mk, includeValue_mk c (a.pull f), action_comparison, pull_map]
  rfl

theorem zero_pull (f : X ⟶ Y) (c : X.right.IsPreconnected)
    (d : Y.right.IsPreconnected) (a : BasedClass M q Y) :
    action (pointedHomotopyType.map f) ((mk Y d rfl a).includeValue 0) =
      (mk X c rfl (a.pull f)).includeValue 0 :=
  (includeValue_pull f c d a 0).trans (congrArg (mk X c rfl (a.pull f)).includeValue
    (map_zero (a.system.pullCohomology q f.right).hom))

end EtaleHomotopy.LocalSystem.Homotopy.Model
