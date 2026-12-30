/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.FundamentalGroup
public import Nyll.EtaleHomotopy.Pro.Completion.TowerCone
public import Nyll.EtaleHomotopy.Pro.Completion.WeakEquivalence

/-!
# Fundamental groups of the coskeleton tower

The fundamental groupoid only uses the two-truncation. The unit into
the `n`-coskeleton therefore preserves the simplicial fundamental group
for `2 ≤ n`. Passing to the tail gives a natural comparison for towers,
including the derived tower of a pointed pro-simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Coskeleton

/-- The unit from a pointed simplicial set to its coskeleton. -/
def pointedUnit (n : ℕ) : 𝟭 PointedSSet.{u} ⟶ pointed n :=
  PointedSSet.toWithUnit (unit n)

/-- The pointed units commute with the tower transitions. -/
theorem pointedUnit_lower (X : PointedSSet.{u}) {m n : ℕ} (h : m ≤ n) :
    (pointedUnit n).app X ≫ (pointedLower h).app X = (pointedUnit m).app X :=
  Under.UnderMorphism.ext (unit_lower X.right h)

/-- The fundamental group of a pointed simplicial set is unchanged by
coskeleton in degrees at least two. -/
theorem isIso_pointedUnit_π₁ (X : PointedSSet.{u}) {n : ℕ} (h : 2 ≤ n) :
    IsIso (simplicialπ₁.map ((pointedUnit n).app X)) := by
  have : (SSet.mapFundamentalGroupoid ((pointedUnit n).app X).right).IsEquivalence :=
    SSet.isEquivalence_mapFundamentalGroupoid _ (unit_truncation X.right h)
  exact simplicialπ₁_isIso_of_fullyFaithful _

/-- The natural cone from the original pointed simplicial set to its positive tower. -/
def unitCone : Functor.const ℕᵒᵖ ⟶ pointedTower.{u}.flip where
  app X :=
    { app k := (pointedUnit (k.unop + 1)).app X
      naturality := fun _ _ f ↦ (Category.id_comp _).trans
        (pointedUnit_lower X (Nat.succ_le_succ f.unop.le)).symm }
  naturality _ _ f := NatTrans.ext (funext fun k ↦ (pointedUnit (k.unop + 1)).naturality f)

/-- The corresponding cone of fundamental groups. -/
def π₁Cone : simplicialπ₁.{u} ⋙ Functor.const ℕᵒᵖ ⟶
    pointedTower.flip ⋙ (Functor.whiskeringRight _ _ _).obj simplicialπ₁ where
  app X :=
    { app k := simplicialπ₁.map ((unitCone.app X).app k)
      naturality := by
        intro i j f
        have e := (pointedUnit_lower X (Nat.succ_le_succ f.unop.le)).symm
        exact (Category.id_comp _).trans ((congrArg simplicialπ₁.map e).trans
          (simplicialπ₁.map_comp ((pointedUnit (i.unop + 1)).app X)
            ((pointedLower (Nat.succ_le_succ f.unop.le)).app X))) }
  naturality X Y f := by
    refine NatTrans.ext (funext fun k ↦ ?_)
    exact (simplicialπ₁.map_comp f ((unitCone.app Y).app k)).symm.trans
      ((congrArg simplicialπ₁.map (NatTrans.congr_app (unitCone.naturality f) k)).trans
        (simplicialπ₁.map_comp ((unitCone.app X).app k) ((pointedTower.flip.map f).app k)))

/-- After discarding the first leg, the cone of fundamental groups is levelwise invertible. -/
theorem π₁Cone_tail (X : PointedSSet.{u}) (k : ℕᵒᵖ) :
    IsIso ((π₁Cone.app X).app ((Pro.Tower.tail 1).obj k)) :=
  isIso_pointedUnit_π₁ X (n := k.unop + 1 + 1) (by omega)

/-- The actual simplicial fundamental pro-group of the derived tower is
the fundamental pro-group of the singular realizations. -/
def proDerivedSingularπ₁Iso :
    Pro.map.{w, t} singularRealizationπ₁.{u} ≅ proDerived ⋙ ProSSet.π₁ := by
  let α : singularRealizationπ₁.{u} ⋙ Functor.const ℕᵒᵖ ⟶
      derived ⋙ (Functor.whiskeringRight _ _ _).obj simplicialπ₁ :=
    Functor.whiskerLeft singularRealization π₁Cone
  have := Pro.Tower.isIso_coneMap.{w, t} α (Pro.Tower.tail 1)
    (fun X ↦ π₁Cone_tail (singularRealization.obj X))
  exact asIso (Pro.Tower.coneMap α) ≪≫ Pro.Tower.extendPost derived simplicialπ₁

end EtaleHomotopy.Coskeleton
