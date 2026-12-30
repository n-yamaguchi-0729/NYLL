/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameRefinement
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Sections with local coefficients

For a frame on the vertices, cochains on simplices agree with sections on
the diagonal. This identification respects all simplex operators, maps
of coefficients and further refinements of the hypercover.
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
  (φ : V ⟶ U) {s t : SimplexCategory}

/-- The vertex coefficient system of the original hypercover, pulled
back to a refinement. -/
abbrev refinedSystem : LocalSystem (components.obj V.diagonal) D :=
  (frameSystem U T e).pullback (components.map φ.down.diagonal)

omit [T.Full] [T.Faithful] [LocallyNoetherianLevels X] in
/-- Evaluation in the refined vertex frame. -/
def frameEval (x : (components.obj V.diagonal).obj (op s)) :
    F.obj (op (V.diagonalOpen (op s))) ⟶ T.obj A :=
  (e.refineFrame φ).eval (V.firstVertexMap (op s)) x

omit [T.Full] [T.Faithful] [LocallyNoetherianLevels X] in
theorem frameEval_ext {P : C} {f g : P ⟶ F.obj (op (V.diagonalOpen (op s)))}
    (h : ∀ x, f ≫ frameEval T e φ (s := s) x = g ≫ frameEval T e φ (s := s) x) :
    f = g :=
  (e.refineFrame φ).hom_ext (V.firstVertexMap (op s)) h

theorem frameEval_transport (a : s ⟶ t)
    (x : (components.obj V.diagonal).obj (op t)) :
    frameEval T e φ ((components.obj V.diagonal).map a.op x) ≫
        T.map ((refinedSystem T e φ).transport a (y := x) rfl) =
      F.map (((diagonalOpens X).obj V).map a.op).op ≫ frameEval T e φ x := by
  have h := eval_frameTransport V T (e.refineFrame φ) a.op (x := x) rfl
  rw [frameTransport_refine] at h
  exact h

variable [HasProducts.{u} D] [PreservesLimitsOfSize.{u, u} T]

/-- The sheaf sections on the diagonal are the product of the fibers
over the simplices of the corresponding degree. -/
def frameSections (s : SimplexCategory) :
    T.obj ((refinedSystem T e φ).sections s) ≅ F.obj (op (V.diagonalOpen (op s))) :=
  (isLimitOfHasProductOfPreservesLimit T
    (fun x : (components.obj V.diagonal).obj (op s) ↦ (refinedSystem T e φ).fiber x)
    ).conePointUniqueUpToIso ((e.refineFrame φ).isLimit (V.firstVertexMap (op s)))

@[reassoc]
theorem frameSections_hom_eval (x : (components.obj V.diagonal).obj (op s)) :
    (frameSections T e φ s).hom ≫ frameEval T e φ x =
      T.map ((refinedSystem T e φ).eval x) :=
  (isLimitOfHasProductOfPreservesLimit T
    (fun y : (components.obj V.diagonal).obj (op s) ↦ (refinedSystem T e φ).fiber y)
    ).conePointUniqueUpToIso_hom_comp ((e.refineFrame φ).isLimit (V.firstVertexMap (op s)))
      (Discrete.mk x)

theorem frameSections_naturality (a : s ⟶ t) :
    T.map ((refinedSystem T e φ).sectionsMap a) ≫ (frameSections T e φ t).hom =
      (frameSections T e φ s).hom ≫ F.map (((diagonalOpens X).obj V).map a.op).op := by
  refine frameEval_ext T e φ fun x ↦ ?_
  erw [Category.assoc, Category.assoc, frameSections_hom_eval, ← T.map_comp,
    (refinedSystem T e φ).sectionsMap_eval a (y := x) rfl, T.map_comp,
    ← frameEval_transport T e φ a x, frameSections_hom_eval_assoc]
  rfl

end EtaleHomotopy.EtaleFrame
