/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeSection
public import Nyll.EtaleHomotopy.Comparison.FrameSectionsMap

/-!
# Pullback of sections in vertex coordinates

For a square of hypercovers, evaluation in the pulled back frame
recovers the sections pulled along the map on simplicial components.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleFrame

open SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} {f : Y ⟶ X}
  {U U' : SimplicialHypercover X} {V V' : SimplicialHypercover Y}
  (φ : V.Hom U f) (ψ : V'.Hom U' f) (i : V ⟶ V') (j : U ⟶ U')
  (h : i.down.diagonal ≫ ψ.diagonal = φ.diagonal ≫ j.down.diagonal)
  {C D : Type*} [Category* C] [Category* D]
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {G : (EtaleOpen Y)ᵒᵖ ⥤ C}
  (T : D ⥤ C) {A : D}
  (e : EtaleFrame F U'.vertexOpen (T.obj A))
  (d : EtaleFrame G (SiteMap.obj f U'.vertexOpen) (T.obj A))
  (η : F ⟶ (siteMap f).op ⋙ G)
  (hη : d.const (𝟙 _) = e.const (𝟙 _) ≫ η.app (op U'.vertexOpen))

variable [LocallyNoetherianLevels X]

include h hη in
theorem frameEval_baseChange {s : SimplexCategory}
    (x : (components.obj V.diagonal).obj (op s)) :
    η.app (op (U.diagonalOpen (op s))) ≫ G.map (φ.diagonalBaseMap (op s)).op ≫
        frameEval T (d.restrict (ψ.diagonalBaseMap (op ⦋0⦌))) i x =
      frameEval T e j ((components.map φ.diagonal).app _ x) := by
  let p := U.firstVertexMap (op s) ≫ ((diagonalOpens X).map j).app (op ⦋0⦌)
  let q := V.firstVertexMap (op s) ≫ ((diagonalOpens Y).map i).app (op ⦋0⦌)
  have t : q ≫ ψ.diagonalBaseMap (op ⦋0⦌) =
      φ.diagonalBaseMap (op s) ≫ SiteMap.map f p := by
    unfold p q
    erw [Category.assoc, φ.diagonalBaseMap_square ψ i j h, SiteMap.map_comp,
      ← φ.diagonalBaseMap_naturality_assoc (PrincipalDescent.first (op s))]
    rfl
  let v : ConnectedComponents (V.diagonalOpen (op s)).left := x
  change η.app _ ≫ G.map _ ≫ d.eval (q ≫ ψ.diagonalBaseMap (op ⦋0⦌)) v = _
  erw [t, eval_siteUnit_restrict f e d η hη, φ.diagonalBaseMap_fst]
  rfl

private theorem equal_app {K : SSet.{u}} {L M : LocalSystem K D}
    (a : L = M) (x : K.Elementsᵒᵖ) :
    (eqToHom a).hom.app x = eqToHom (congrArg (fun R ↦ R.obj.obj x) a) := by
  subst M
  rfl

variable [T.Full] [T.Faithful] [HasProducts.{u} D]

private theorem pullAlong_frame_eval {Z W : SSet.{u}} {q : Z ⟶ components.obj U'.diagonal}
    {r : W ⟶ components.obj U'.diagonal} (a : Z ⟶ W) (k : a ≫ r = q)
    {s : SimplexCategory} (x : Z.obj (op s)) :
    ((frameSystem U' T e).pullAlong a k).app s ≫ ((frameSystem U' T e).pullback q).eval x =
      ((frameSystem U' T e).pullback r).eval (a.app _ x) := by
  subst q
  exact ((frameSystem U' T e).pullback r).pullSections_eval a x

variable [LocallyNoetherianLevels Y] [PreservesLimitsOfSize.{u, u} T]

include h hη in
/-- On each degree the pullback map on simplices, followed by the
identification of the pulled back coefficients, recovers sheaf pullback. -/
theorem frameSections_baseChange
    (k : components.map φ.diagonal ≫ components.map j.down.diagonal =
      components.map i.down.diagonal ≫ components.map ψ.diagonal) (s : SimplexCategory) :
    T.map (((frameSystem U' T e).pullAlong (components.map φ.diagonal) k ≫
      LocalSystem.changeMap ((LocalSystem.pullbackFunctor D
        (components.map i.down.diagonal)).map
          (eqToHom (frameSystem_baseChange ψ T e d η hη).symm))).app s) ≫
        (frameSections T (d.restrict (ψ.diagonalBaseMap (op ⦋0⦌))) i s).hom =
      (frameSections T e j s).hom ≫ η.app (op (U.diagonalOpen (op s))) ≫
        G.map (φ.diagonalBaseMap (op s)).op := by
  refine frameEval_ext T (d.restrict (ψ.diagonalBaseMap (op ⦋0⦌))) i fun x ↦ ?_
  have a : (eqToHom (frameSystem_baseChange ψ T e d η hη).symm).hom.app
      (op ((components.obj V'.diagonal).elementsMk _
        ((components.map i.down.diagonal).app _ x))) = 𝟙 A :=
    equal_app _ _
  erw [Category.assoc, Category.assoc, Category.assoc, frameSections_hom_eval,
    ← T.map_comp, NatTrans.comp_app, Category.assoc, LocalSystem.change_eval, a,
    Category.comp_id, pullAlong_frame_eval T e _ k x,
    frameEval_baseChange φ ψ i j h T e d η hη, frameSections_hom_eval]
  rfl

end EtaleHomotopy.EtaleFrame
