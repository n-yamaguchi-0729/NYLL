/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.DegreeFunctor

/-!
# The adjunction for evaluation in one simplicial degree

Friedlander (1973), Lemma 2.3(b). The actual adjunction on simplicial
objects of the small étale site is induced by evaluation of a simplex
at the identity coordinate.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram.DegreePower

variable (X : Scheme.{u}) (p : ℕ)

/-- Evaluate a simplicial étale scheme at the prescribed degree. -/
abbrev evaluate : SimplicialObject X.Etale ⥤ X.Etale :=
  (CategoryTheory.evaluation _ _).obj (op ⦋p⦌)

variable {X} (U : SimplicialObject X.Etale) (A : X.Etale)

/-- A map from the given degree extends to a simplicial map. -/
def extend (a : U _⦋p⦌ ⟶ A) : U ⟶ (coextend X p).obj A :=
  (ofDegree (U := ofLevels U) (p := p) (f := 𝟙 X) A.hom a.left
    ((MorphismProperty.Over.w a).trans (Category.comp_id _).symm)).levels

@[reassoc]
theorem extend_proj (a : U _⦋p⦌ ⟶ A) {n : ℕ} (d : ⦋p⦌ ⟶ ⦋n⦌) :
    ((extend p U A a).app (op ⦋n⦌)).left ≫ proj A.hom d = (U.map d.op).left ≫ a.left :=
  ofDegree_proj (U := ofLevels U) (p := p) (f := 𝟙 X) A.hom a.left
    ((MorphismProperty.Over.w a).trans (Category.comp_id _).symm) d

/-- Evaluation at the identity coordinate. -/
def counit : (evaluate X p).obj ((coextend X p).obj A) ⟶ A :=
  MorphismProperty.Over.homMk (proj A.hom (𝟙 ⦋p⦌)) (proj_q _ _)

/-- The adjunction bijection between arrows in the site and simplicial maps. -/
def equiv : ((evaluate X p).obj U ⟶ A) ≃ (U ⟶ (coextend X p).obj A) where
  toFun := extend p U A
  invFun b := (evaluate X p).map b ≫ counit p A
  left_inv a := MorphismProperty.Over.Hom.ext (ofDegree_id (U := ofLevels U) (p := p)
    (f := 𝟙 X) A.hom a.left ((MorphismProperty.Over.w a).trans (Category.comp_id _).symm))
  right_inv b := by
    have h := (homEquiv A.hom (ofLevels U) p (𝟙 X)).left_inv
      (Hom.ofLevels (V := degreePower p A.hom) b)
    refine NatTrans.ext (funext fun n => MorphismProperty.Over.Hom.ext ?_)
    exact congrArg (fun k => k.app n.unop.len trivial) h

variable (X)

/-- Coextension from degree p is right adjoint to degree evaluation. -/
def adjunction : evaluate X p ⊣ coextend X p :=
  Adjunction.mkOfHomEquiv
    { homEquiv := equiv p
      homEquiv_naturality_left_symm := by
        intro U V A a b
        exact MorphismProperty.Over.Hom.ext (Category.assoc _ _ _)
      homEquiv_naturality_right := by
        intro U A B a b
        refine NatTrans.ext (funext fun n => MorphismProperty.Over.Hom.ext ?_)
        change ((extend p U B (a ≫ b)).app (op ⦋n.unop.len⦌)).left =
          ((extend p U A a).app (op ⦋n.unop.len⦌)).left ≫
            (onArrow p b).app n.unop.len trivial
        apply hom_ext B.hom
        intro d
        erw [extend_proj, Category.assoc, onArrow_proj, extend_proj_assoc]
        rfl }

end EtaleHomotopy.EtaleDiagram.DegreePower
