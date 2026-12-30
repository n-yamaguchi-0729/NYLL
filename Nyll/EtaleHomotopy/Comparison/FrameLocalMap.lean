/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameSystemMap

/-!
# Reading a morphism of local systems in vertex coordinates

A coefficient morphism on the simplicial set of components gives a
map of sections whenever the test open maps to a diagonal open.
The transport law makes this map independent of the face selected.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  (U : SimplicialHypercover X) {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful]
  {F G : (EtaleOpen X)ᵒᵖ ⥤ C} {A B : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A)) (d : EtaleFrame G U.vertexOpen (T.obj B))
  (τ : frameSystem U T e ⟶ frameSystem U T d)
  {s t : SimplexCategoryᵒᵖ} {V W : EtaleOpen X}

/-- The coefficient morphism on the fiber over one simplex. -/
def simplexHom (x : (components.obj U.diagonal).obj s) : T.obj A ⟶ T.obj B :=
  T.map (τ.hom.app (op ((components.obj U.diagonal).elementsMk _ x)))

theorem simplexHom_naturality (a : s ⟶ t) {x : (components.obj U.diagonal).obj s}
    {y : (components.obj U.diagonal).obj t} (h : (components.obj U.diagonal).map a x = y) :
    T.map (frameTransport U T e a x) ≫ simplexHom U T e d τ x =
      simplexHom U T e d τ y ≫ T.map (frameTransport U T d a x) := by
  unfold simplexHom
  erw [← T.map_comp, ← T.map_comp]
  let K := components.obj U.diagonal
  let f : K.elementsMk s x ⟶ K.elementsMk t y := Functor.Elements.homMk a h
  exact congrArg (T.map (X := A) (Y := B)) (τ.hom.naturality f.op)

omit [T.Faithful] in
/-- Transport in the chosen coordinates on an arbitrary test open. -/
@[reassoc]
theorem eval_transport_test (a : s ⟶ t) (p : V ⟶ U.diagonalOpen s)
    (x : ConnectedComponents V.left) :
    e.eval ((p ≫ ((diagonalOpens X).obj U).map a) ≫ U.firstVertexMap t) x ≫
        T.map (frameTransport U T e a (schemeComponents.map p.left x)) =
      e.eval (p ≫ U.firstVertexMap s) x := by
  let b := ((diagonalOpens X).obj U).map a
  unfold frameTransport
  rw [Functor.map_preimage]
  change e.eval ((p ≫ b) ≫ U.firstVertexMap t) x ≫
    e.coordinate e (𝟙 F) (b ≫ U.firstVertexMap t) (U.firstVertexMap s)
      (schemeComponents.map p.left x) = _
  rw [Category.assoc p, ← e.coordinate_restrict, eval_coordinate, NatTrans.id_app, Category.id_comp]

/-- The induced map of sections above one diagonal open. -/
def localMap (p : V ⟶ U.diagonalOpen s) : F.obj (op V) ⟶ G.obj (op V) :=
  Fan.IsLimit.lift (d.isLimit (p ≫ U.firstVertexMap s)) fun x ↦
    e.eval (p ≫ U.firstVertexMap s) x ≫ simplexHom U T e d τ (schemeComponents.map p.left x)

@[reassoc]
theorem localMap_eval (p : V ⟶ U.diagonalOpen s) (x : ConnectedComponents V.left) :
    localMap U T e d τ p ≫ d.eval (p ≫ U.firstVertexMap s) x =
      e.eval (p ≫ U.firstVertexMap s) x ≫ simplexHom U T e d τ (schemeComponents.map p.left x) :=
  Fan.IsLimit.fac (d.isLimit (p ≫ U.firstVertexMap s)) _ x

/-- The local map does not change when the simplex is restricted. -/
theorem localMap_face (p : V ⟶ U.diagonalOpen s) (a : s ⟶ t) :
    localMap U T e d τ (p ≫ ((diagonalOpens X).obj U).map a) = localMap U T e d τ p := by
  refine d.hom_ext (p ≫ U.firstVertexMap s) fun x ↦ ?_
  let y : (components.obj U.diagonal).obj s := schemeComponents.map p.left x
  let z : (components.obj U.diagonal).obj t :=
    schemeComponents.map (p ≫ ((diagonalOpens X).obj U).map a).left x
  have h : (components.obj U.diagonal).map a y = z := by
    dsimp only [z]
    rw [EtaleOpen.comp_left, schemeComponents.map_comp]
    rfl
  erw [localMap_eval U T e d τ p, ← eval_transport_test U T d a p,
    localMap_eval_assoc, ← simplexHom_naturality U T e d τ a h, eval_transport_test_assoc]

/-- Restrictions of local maps agree with local maps on smaller opens. -/
theorem localMap_restrict (g : W ⟶ V) (p : V ⟶ U.diagonalOpen s) :
    F.map g.op ≫ localMap U T e d τ (g ≫ p) = localMap U T e d τ p ≫ G.map g.op := by
  refine d.hom_ext ((g ≫ p) ≫ U.firstVertexMap s) fun x ↦ ?_
  erw [Category.assoc (F.map g.op), Category.assoc (localMap U T e d τ p),
    localMap_eval, Category.assoc g, e.naturality_assoc,
    d.naturality, localMap_eval, EtaleOpen.comp_left, schemeComponents.map_comp]
  rfl

end EtaleHomotopy.EtaleFrame
