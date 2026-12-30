/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameSections

/-!
# Naturality of sections in vertex coordinates

Evaluation on each pulled-back simplex detects refinement maps on
cochains, and carries changes of coefficients to the corresponding
maps of sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U V W : SimplicialHypercover X} {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful]
  {F G : (EtaleOpen X)ᵒᵖ ⥤ C} {A B : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (d : EtaleFrame G U.vertexOpen (T.obj B))
  (φ : V ⟶ U) {s : SimplexCategory} [HasProducts.{u} D]

private theorem pullAlong_eval {Y Z : SSet.{u}} {q : Y ⟶ components.obj U.diagonal}
    {r : Z ⟶ components.obj U.diagonal} (f : Y ⟶ Z) (h : f ≫ r = q)
    (x : Y.obj (op s)) :
    ((frameSystem U T e).pullAlong f h).app s ≫ ((frameSystem U T e).pullback q).eval x =
      ((frameSystem U T e).pullback r).eval (f.app _ x) := by
  subst q
  exact ((frameSystem U T e).pullback r).pullSections_eval f x

variable [PreservesLimitsOfSize.{u, u} T]

/-- The product identification respects maps of hypercovers over the
chosen stage. -/
theorem frameSections_refine (ψ : W ⟶ V) {q : W ⟶ U} (h : ψ ≫ φ = q)
    (k : components.map ψ.down.diagonal ≫ components.map φ.down.diagonal =
      components.map q.down.diagonal) (s : SimplexCategory) :
    T.map (((frameSystem U T e).pullAlong (components.map ψ.down.diagonal) k).app s) ≫
        (frameSections T e q s).hom =
      (frameSections T e φ s).hom ≫ F.map (((diagonalOpens X).map ψ).app (op s)).op := by
  refine frameEval_ext T e q fun x ↦ ?_
  have a : F.map (((diagonalOpens X).map ψ).app (op s)).op ≫ frameEval T e q x =
      frameEval T e φ ((components.map ψ.down.diagonal).app _ x) :=
    refineEval φ e ψ h x
  erw [Category.assoc, Category.assoc, frameSections_hom_eval, ← T.map_comp,
    pullAlong_eval T e _ k x, a, frameSections_hom_eval]
  rfl

/-- The product identification respects coefficient morphisms. -/
theorem frameSections_change (f : F ⟶ G) (s : SimplexCategory) :
    T.map (LocalSystem.change ((LocalSystem.pullbackFunctor D
        (components.map φ.down.diagonal)).map (frameSystemMap U T e d f)) s) ≫
        (frameSections T d φ s).hom =
      (frameSections T e φ s).hom ≫ f.app (op (V.diagonalOpen (op s))) := by
  refine frameEval_ext T d φ fun x ↦ ?_
  have a := eval_vertexCoordinate V T (e.refineFrame φ) (d.refineFrame φ) f x
  rw [vertexCoordinate_refine] at a
  have b : frameEval T e φ x ≫
      T.map (vertexCoordinate U T e d f ((components.map φ.down.diagonal).app _ x)) =
        f.app (op (V.diagonalOpen (op s))) ≫ frameEval T d φ x := a
  erw [Category.assoc, Category.assoc, frameSections_hom_eval, ← T.map_comp,
    LocalSystem.change_eval, T.map_comp, ← b, frameSections_hom_eval_assoc]
  rfl

end EtaleHomotopy.EtaleFrame
