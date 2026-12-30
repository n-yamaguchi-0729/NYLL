/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.DegreeFunctor
public import Nyll.EtaleHomotopy.Hypercover.FiberProduct

/-!
# Refine a chosen degree by pulling back the coextension

Friedlander (1973), Lemma 2.3(c). The projection of the pullback in the
chosen degree factors through the given étale morphism, by projecting to
the identity operator. If that morphism is surjective, the refinement
is special.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram.DegreePower

variable {X : Scheme.{u}} (U : EtaleDiagram X allDegrees) (p : ℕ)

/-- Every simplex has a family of restrictions to its p-simplices. -/
def unit : U.Hom (degreePower p (U.π p trivial)) (𝟙 X) :=
  ofDegree (U := U) (p := p) _ (𝟙 _) ((Category.id_comp _).trans (Category.comp_id _).symm)

@[reassoc]
theorem unit_id : (unit U p).app p trivial ≫ proj (U.π p trivial) (𝟙 ⦋p⦌) = 𝟙 _ :=
  ofDegree_id (U := U) (p := p) (f := 𝟙 X) _ _
    ((Category.id_comp _).trans (Category.comp_id _).symm)

variable {p} {A : X.Etale} (a : A ⟶ U.levelOpen p)

/-- Pull the coextension of the given map back along the unit. -/
abbrev refineDegree : EtaleDiagram X allDegrees :=
  fiberProduct (unit U p) (onArrow p a)

/-- The resulting morphism of simplicial schemes. -/
abbrev projection : (refineDegree U a).Hom U (𝟙 X) :=
  fiberFst (unit U p) (onArrow p a)

/-- A surjection gives a special refinement. -/
theorem isSpecial_projection [Surjective a.left] : (projection U a).IsSpecial :=
  isSpecial_fiberFst _ _ (isSpecial_onArrow p a)

/-- The factor of the refined p-simplices in the chosen étale scheme. -/
def factor : (refineDegree U a).obj p trivial ⟶ A.left :=
  (fiberSnd (unit U p) (onArrow p a)).app p trivial ≫ proj A.hom (𝟙 ⦋p⦌)

@[reassoc]
theorem factor_left : factor U a ≫ a.left = (projection U a).app p trivial := by
  have e := (isPullback_fiber (unit U p) (onArrow p a) p trivial).w
  rw [factor, Category.assoc, ← onArrow_proj p a, ← Category.assoc, ← e]
  erw [Category.assoc, unit_id, Category.comp_id]

end EtaleHomotopy.EtaleDiagram.DegreePower
