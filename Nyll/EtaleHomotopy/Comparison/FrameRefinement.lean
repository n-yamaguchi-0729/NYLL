/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameSystemMap

/-!
# Pullback of vertex coordinates to a refinement

Restricting the frame and pulling back its coefficient system agree.
The identification also respects coefficient morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {U V W : SimplicialHypercover X}

@[reassoc]
theorem SimplicialHypercover.firstVertexMap_naturality (φ : V ⟶ U)
    (s : SimplexCategoryᵒᵖ) :
    V.firstVertexMap s ≫ ((diagonalOpens X).map φ).app (op ⦋0⦌) =
      ((diagonalOpens X).map φ).app s ≫ U.firstVertexMap s :=
  ((diagonalOpens X).map φ).naturality (PrincipalDescent.first s)

namespace EtaleFrame

variable {C D : Type*} [Category* C] [Category* D] (T : D ⥤ C) [T.Full] [T.Faithful]
  {F G : (EtaleOpen X)ᵒᵖ ⥤ C} {A B : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (d : EtaleFrame G U.vertexOpen (T.obj B))
  (φ : V ⟶ U) {s t : SimplexCategoryᵒᵖ}

/-- Restriction to the vertex open of a finer hypercover. -/
def refineFrame {R : C} (b : EtaleFrame F U.vertexOpen R) (φ : V ⟶ U) :
    EtaleFrame F V.vertexOpen R :=
  b.restrict (((diagonalOpens X).map φ).app (op ⦋0⦌))

/-- Evaluation on a refinement is natural for further refinements. -/
@[reassoc]
theorem refineEval {R : C} (b : EtaleFrame F U.vertexOpen R)
    (ψ : W ⟶ V) {q : W ⟶ U} (h : ψ ≫ φ = q) (x : (components.obj W.diagonal).obj s) :
    F.map (((diagonalOpens X).map ψ).app s).op ≫
        (b.refineFrame q).eval (W.firstVertexMap s) x =
      (b.refineFrame φ).eval (V.firstVertexMap s) ((components.map ψ.down.diagonal).app s x) := by
  subst q
  change F.map _ ≫ b.eval (W.firstVertexMap s ≫ _) x =
    b.eval (V.firstVertexMap s ≫ _) _
  erw [(diagonalOpens X).map_comp ψ φ, NatTrans.comp_app,
    firstVertexMap_naturality_assoc ψ s, b.naturality]
  rfl

variable [LocallyNoetherianLevels X]

omit [T.Faithful] in
theorem frameTransport_refine (a : s ⟶ t) (x : (components.obj V.diagonal).obj s) :
    frameTransport V T (e.refineFrame φ) a x =
      frameTransport U T e a ((components.map φ.down.diagonal).app s x) := by
  let j := (diagonalOpens X).map φ
  have h : (((diagonalOpens X).obj V).map a ≫ V.firstVertexMap t) ≫ j.app (op ⦋0⦌) =
      j.app s ≫ ((diagonalOpens X).obj U).map a ≫ U.firstVertexMap t := by
    rw [Category.assoc, ← j.naturality_assoc a]
    exact congrArg (((diagonalOpens X).obj V).map a ≫ ·)
      (firstVertexMap_naturality φ t)
  have k : V.firstVertexMap s ≫ j.app (op ⦋0⦌) = j.app s ≫ U.firstVertexMap s :=
    firstVertexMap_naturality φ s
  let v : ConnectedComponents (V.diagonalOpen s).left := x
  refine congrArg (T.preimage (X := A) (Y := A)) ?_
  change e.coordinate e (𝟙 F)
    ((((diagonalOpens X).obj V).map a ≫ V.firstVertexMap t) ≫ j.app (op ⦋0⦌))
    (V.firstVertexMap s ≫ j.app (op ⦋0⦌)) v = _
  rw [h, k]
  exact e.coordinate_restrict e (𝟙 F)
    (((diagonalOpens X).obj U).map a ≫ U.firstVertexMap t) (U.firstVertexMap s) (j.app s) v

omit [T.Faithful] in
theorem vertexCoordinate_refine (f : F ⟶ G) (x : (components.obj V.diagonal).obj s) :
    vertexCoordinate V T (e.refineFrame φ) (d.refineFrame φ) f x =
      vertexCoordinate U T e d f ((components.map φ.down.diagonal).app s x) := by
  let p := V.firstVertexMap s ≫ ((diagonalOpens X).map φ).app (op ⦋0⦌)
  change T.preimage (e.coordinate d f p p x) = _
  dsimp only [p]
  erw [firstVertexMap_naturality, e.coordinate_restrict]
  rfl

/-- The local coefficient system commutes with refinement. -/
theorem frameSystem_pullback :
    frameSystem V T (e.refineFrame φ) =
      (frameSystem U T e).pullback (components.map φ.down.diagonal) := by
  apply ObjectProperty.FullSubcategory.ext
  exact Functor.hext (fun _ ↦ rfl) fun _ y f ↦
    heq_of_eq (frameTransport_refine T e φ f.unop.hom y.unop.val)

end EtaleFrame

end EtaleHomotopy
