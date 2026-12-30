/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.DegreeSpecial
public import Nyll.EtaleHomotopy.Descent.RefinementLevels

/-!
# Coextension as a functor on the small étale site

The target category is the category of simplicial objects in the small
étale site. We retain the explicit étale diagrams to express specialness.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram

variable {X : Scheme.{u}}

/-- Regard a simplicial object of the small étale site as an augmented diagram. -/
def ofLevels (U : SimplicialObject X.Etale) : EtaleDiagram X allDegrees where
  obj n _ := (U _⦋n⦌).left
  π n _ := (U _⦋n⦌).hom
  etale n _ := (U _⦋n⦌).prop
  map a _ _ := (U.map a.op).left
  map_π a _ _ := MorphismProperty.Over.w (U.map a.op)
  map_id n _ := congrArg (fun k => k.left) (U.map_id (op ⦋n⦌))
  map_comp a b _ _ _ := congrArg (fun k => k.left) (U.map_comp b.op a.op)

/-- Recover a diagram map from a natural transformation of levels. -/
def Hom.ofLevels {U : SimplicialObject X.Etale} {V : EtaleDiagram X allDegrees}
    (a : U ⟶ V.levels) : (ofLevels U).Hom V (𝟙 X) where
  app n _ := (a.app (op ⦋n⦌)).left
  w n _ := (MorphismProperty.Over.w (a.app (op ⦋n⦌))).trans (Category.comp_id _).symm
  naturality b _ _ := congrArg (fun k => k.left) (a.naturality b.op)

namespace DegreePower

variable (p : ℕ) {A B : X.Etale} (g : A ⟶ B)

/-- The map of augmented diagrams induced by an arrow of the site. -/
def onArrow : (degreePower p A.hom).Hom (degreePower p B.hom) (𝟙 X) :=
  map p B.hom A.hom g.left ((MorphismProperty.Over.w g).trans (Category.comp_id _).symm)

@[reassoc]
theorem onArrow_proj {n : ℕ} (d : ⦋p⦌ ⟶ ⦋n⦌) :
    (onArrow p g).app n trivial ≫ proj B.hom d = proj A.hom d ≫ g.left :=
  map_app_proj p B.hom A.hom g.left
    ((MorphismProperty.Over.w g).trans (Category.comp_id _).symm) d

/-- Part (a) of Lemma 2.3, expressed for arrows of the site. -/
theorem isSpecial_onArrow [Surjective g.left] : (onArrow p g).IsSpecial :=
  isSpecial_map p A.hom B.hom g.left
    ((MorphismProperty.Over.w g).trans (Category.comp_id _).symm)

variable (X)

/-- The coextension functor from dimension p. -/
def coextend : X.Etale ⥤ SimplicialObject X.Etale where
  obj A := (degreePower p A.hom).levels
  map g := (onArrow p g).levels
  map_id A := by
    refine NatTrans.ext (funext fun n => MorphismProperty.Over.Hom.ext ?_)
    change (onArrow p (𝟙 A)).app n.unop.len trivial = 𝟙 _
    apply hom_ext A.hom
    intro d
    rw [onArrow_proj, Category.id_comp]
    exact Category.comp_id _
  map_comp {A B C} a b := by
    refine NatTrans.ext (funext fun n => MorphismProperty.Over.Hom.ext ?_)
    change (onArrow p (a ≫ b)).app n.unop.len trivial =
      (onArrow p a).app n.unop.len trivial ≫ (onArrow p b).app n.unop.len trivial
    apply hom_ext C.hom
    intro d
    rw [onArrow_proj, Category.assoc, onArrow_proj, onArrow_proj_assoc]
    rfl

end DegreePower

end EtaleHomotopy.EtaleDiagram
