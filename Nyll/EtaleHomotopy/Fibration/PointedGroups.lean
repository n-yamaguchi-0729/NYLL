/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.StageClasses
public import Nyll.EtaleHomotopy.Fibration.PointedHomotopy

/-!
# The fundamental groups indexed by pointed homotopy classes

Monodromy associates to a class trivialized by a pointed hypercover
a morphism to a constant group. This description commutes with every
map in the homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u w v

namespace EtaleHomotopy.PointedHR

open PointedFibration

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {U V : PointedHR x}

/-- Triviality persists along maps of the pointed homotopy category. -/
theorem trivialClasses_subset (f : V ⟶ U) :
    trivialClasses G U.as ⊆ trivialClasses G V.as :=
  trivialClasses_mono (exists_map f).choose

variable [LocallyNoetherianLevels X] [PreconnectedSpace T] [(components.obj X).IsPreconnected]
  (t : T)

variable (x) in
/-- The diagram of fundamental groups on the pointed homotopy category. -/
def groups : PointedHR x ⥤ GrpCat.{u} :=
  CategoryTheory.Quotient.lift _ (PointedHypercover.stages x t ⋙ simplicialπ₁)
    (fun _ _ φ ψ _ ↦ PointedHypercover.groupMap_eq t φ ψ)

/-- Classification written using morphisms of the group category. -/
def classEquiv (G : Type u) [Group G] (U : PointedHR x) :
    trivialClasses G U.as ≃ ((groups x t).obj U ⟶ GrpCat.of G) where
  toFun q := GrpCat.ofHom (stageEquiv t G U.as q)
  invFun f := (stageEquiv t G U.as).symm f.hom
  left_inv := (stageEquiv t G U.as).symm_apply_apply
  right_inv f := GrpCat.hom_ext ((stageEquiv t G U.as).apply_symm_apply f.hom)

/-- Naturality of the stage classification in the pointed homotopy category. -/
theorem classEquiv_refine (f : V ⟶ U) (q : trivialClasses G U.as) :
    classEquiv t G V (Set.inclusion (trivialClasses_subset f) q) =
      (groups x t).map f ≫ classEquiv t G U q := by
  obtain ⟨φ, rfl⟩ := exists_map f
  exact GrpCat.hom_ext (stageEquiv_refine t φ q)

/-- The fundamental pro-group along a cofiltered family of pointed hypercovers. -/
def groupSystem {I : Type w} [Category.{v} I] [IsCofiltered I] (D : I ⥤ PointedHR x) :
    Pro.{w, v} GrpCat.{u} :=
  Pro.of (D ⋙ groups x t)

end EtaleHomotopy.PointedHR
