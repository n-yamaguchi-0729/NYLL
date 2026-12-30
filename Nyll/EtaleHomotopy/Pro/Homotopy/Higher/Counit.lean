/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Singular
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Functor

/-!
# Splitting the unit on realized homotopy groups

The counit from the realization of a singular complex respects the
marking induced by the unit. The triangle identity gives a natural
retraction before and after descent to the pointed homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.Higher

open Coskeleton

/-- The realization counit at the underlying space of a pointed simplicial set. -/
def projection (X : PointedSSet.{u}) : |(singularRealization.obj X).right| ⟶ |X.right| :=
  sSetTopAdj.counit.app |X.right|

/-- The triangle identity for the pointed unit. -/
theorem unit_projection (X : PointedSSet.{u}) :
    SSet.toTop.map (singularUnit.app X).right ≫ projection X = 𝟙 |X.right| :=
  sSetTopAdj.left_triangle_components X.right

/-- The pointed singular realization projects to the given marked point. -/
theorem projection_point (X : PointedSSet.{u}) :
    projection X (point (singularRealization.obj X)) = point X := by
  rw [← map_point (singularUnit.app X)]
  exact congrArg (fun f : |X.right| ⟶ |X.right| ↦ f (point X)) (unit_projection X)

variable (n : ℕ) [NeZero n]

/-- The retraction induced by the counit. -/
def projectπ : singularRealization.{u} ⋙ realizedπ n ⟶ realizedπ n where
  app X := GrpCat.ofHom (map (Fin n) (projection X).hom (projection_point X))
  naturality {X Y} f := by
    apply GrpCat.hom_ext
    refine (map_comp (Fin n) _ (map_point (singularRealization.map f))
      _ (projection_point Y)).symm.trans ?_
    refine Eq.trans ?_ (map_comp (Fin n) _ (projection_point X) _ (map_point f))
    exact map_congr _ (congrArg TopCat.Hom.hom
      (sSetTopAdj.counit.naturality (SSet.toTop.map f.right)))

/-- The realization unit is split on all positive homotopy groups. -/
theorem unit_projectπ :
    Functor.whiskerRight singularUnit.{u} (realizedπ n) ≫ projectπ n = 𝟙 (realizedπ n) := by
  refine NatTrans.ext (funext fun X ↦ GrpCat.hom_ext ?_)
  refine (map_comp (Fin n) _ (map_point (singularUnit.app X))
    _ (projection_point X)).symm.trans ?_
  refine Eq.trans ?_ (map_id (Fin n) (point X))
  exact map_congr _ (congrArg TopCat.Hom.hom (unit_projection X))

local instance : Localization.Lifting pointedHomotopyType.{u} pointedWeakEquivalences
    (realizedπ n) (homotopyπ n) := ⟨homotopyπIso n⟩

local instance : Localization.Lifting pointedHomotopyType.{u} pointedWeakEquivalences
    (singularRealization ⋙ realizedπ n) (singularType ⋙ homotopyπ n) :=
  ⟨Functor.isoWhiskerRight singularTypeIso (homotopyπ n) ≪≫
    Functor.isoWhiskerLeft singularRealization (homotopyπIso n)⟩

/-- The section on the homotopy category. -/
def sectionπ : homotopyπ.{u} n ⟶ singularType ⋙ homotopyπ n :=
  Localization.liftNatTrans pointedHomotopyType pointedWeakEquivalences
    (realizedπ n) (singularRealization ⋙ realizedπ n)
    (homotopyπ n) (singularType ⋙ homotopyπ n)
    (Functor.whiskerRight singularUnit (realizedπ n))

/-- The retraction on the homotopy category. -/
def retractπ : singularType.{u} ⋙ homotopyπ n ⟶ homotopyπ n :=
  Localization.liftNatTrans pointedHomotopyType pointedWeakEquivalences
    (singularRealization ⋙ realizedπ n) (realizedπ n)
    (singularType ⋙ homotopyπ n) (homotopyπ n) (projectπ n)

/-- The homotopy groups form a natural retract of the groups computed after
singular realization. -/
theorem section_retractπ : sectionπ.{u} n ≫ retractπ n = 𝟙 (homotopyπ n) := by
  unfold sectionπ retractπ
  rw [Localization.comp_liftNatTrans, unit_projectπ, Localization.liftNatTrans_id]

end EtaleHomotopy.Higher
