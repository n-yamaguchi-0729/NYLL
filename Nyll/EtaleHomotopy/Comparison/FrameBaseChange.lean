/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FramePullbackEval
public import Nyll.EtaleHomotopy.Comparison.VertexCover

/-!
# Naturality of the vertex system under arbitrary base change

For a morphism of hypercovers over a map of simplicial schemes, the
coefficient system determined by a frame pulls back to the system
determined by the inverse image frame over the new vertices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : SimplicialObject Scheme.{u}} {f : Y ⟶ X}
  {U : SimplicialHypercover X} {V : SimplicialHypercover Y} (φ : V.Hom U f)

namespace SimplicialHypercover.Hom

/-- The diagonal map, viewed over the new base. -/
def diagonalBaseMap (s : SimplexCategoryᵒᵖ) :
    V.diagonalOpen s ⟶ SiteMap.obj f (U.diagonalOpen s) where
  base := 𝟙 s
  left := pullback.lift (φ.diagonal.app s) (V.augmentation.app s)
    (NatTrans.congr_app φ.diagonal_augmentation s)
  w := by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ = V.augmentation.app s ≫ Y.map (𝟙 s)
    rw [Y.map_id, Category.comp_id]
    exact pullback.lift_snd _ _ _

@[reassoc]
theorem diagonalBaseMap_fst (s : SimplexCategoryᵒᵖ) :
    (φ.diagonalBaseMap s).left ≫ SiteMap.fst f (U.diagonalOpen s) = φ.diagonal.app s :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem diagonalBaseMap_snd (s : SimplexCategoryᵒᵖ) :
    (φ.diagonalBaseMap s).left ≫ (SiteMap.obj f (U.diagonalOpen s)).hom =
      V.augmentation.app s :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem diagonalBaseMap_naturality {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) :
    ((diagonalOpens Y).obj V).map a ≫ φ.diagonalBaseMap t =
      φ.diagonalBaseMap s ≫ SiteMap.map f (((diagonalOpens X).obj U).map a) := by
  refine EtaleOpen.hom_ext ?_ (SiteMap.hom_ext f ?_ ?_)
  · exact (Category.comp_id _).trans ((V.diagonalOpen_map_base a).trans
      ((U.diagonalOpen_map_base a).symm.trans (Category.id_comp _).symm))
  · let p := ((diagonalOpens X).obj U).map a
    have h : (φ.diagonalBaseMap s).left ≫ (SiteMap.map f p).left ≫
        SiteMap.fst f (U.diagonalOpen t) = φ.diagonal.app s ≫ U.diagonal.map a :=
      (congrArg ((φ.diagonalBaseMap s).left ≫ ·) (SiteMap.map_fst f p)).trans
        (φ.diagonalBaseMap_fst_assoc s p.left)
    exact (Category.assoc _ _ _).trans
      (((congrArg (V.diagonal.map a ≫ ·) (φ.diagonalBaseMap_fst t)).trans
        (φ.diagonal.naturality a)).trans (h.symm.trans (Category.assoc _ _ _).symm))
  · let p := ((diagonalOpens X).obj U).map a
    have h : (φ.diagonalBaseMap s).left ≫ (SiteMap.map f p).left ≫
        (SiteMap.obj f (U.diagonalOpen t)).hom = V.augmentation.app s ≫ Y.map a :=
      (congrArg ((φ.diagonalBaseMap s).left ≫ ·) (SiteMap.map_snd f p)).trans
        ((φ.diagonalBaseMap_snd_assoc s (Y.map p.base)).trans
          (congrArg (fun r ↦ V.augmentation.app s ≫ Y.map r) (U.diagonalOpen_map_base a)))
    exact (Category.assoc _ _ _).trans
      (((congrArg (V.diagonal.map a ≫ ·) (φ.diagonalBaseMap_snd t)).trans
        (V.augmentation.naturality a)).trans (h.symm.trans (Category.assoc _ _ _).symm))

end SimplicialHypercover.Hom

namespace EtaleFrame

open SimplicialHypercover

variable {C D : Type*} [Category* C] [Category* D]
  {F : (EtaleOpen X)ᵒᵖ ⥤ C} {G : (EtaleOpen Y)ᵒᵖ ⥤ C}
  [LocallyNoetherianLevels X] [LocallyNoetherianLevels Y]

/-- Transition functions pull back along the projection to the original site. -/
theorem transition_siteUnit {W Z : EtaleOpen X} {A : C}
    (e : EtaleFrame F W A) (d : EtaleFrame G (SiteMap.obj f W) A)
    (η : F ⟶ (siteMap f).op ⋙ G)
    (h : d.const (𝟙 _) = e.const (𝟙 _) ≫ η.app (op W))
    (p q : Z ⟶ W) {R : EtaleOpen Y} (g : R ⟶ SiteMap.obj f Z)
    (x : ConnectedComponents R.left) :
    d.coordinate d (𝟙 _) (g ≫ SiteMap.map f p) (g ≫ SiteMap.map f q) x =
      e.coordinate e (𝟙 _) p q (schemeComponents.map (g.left ≫ SiteMap.fst f Z) x) := by
  let y : ConnectedComponents Z.left := schemeComponents.map (g.left ≫ SiteMap.fst f Z) x
  apply (cancel_epi (e.eval p y)).mp
  erw [e.eval_coordinate, ← eval_siteUnit_restrict f e d η h p g x, Category.assoc,
    Category.assoc, d.eval_coordinate, NatTrans.id_app, Category.id_comp, NatTrans.id_app,
    Category.id_comp, eval_siteUnit_restrict f e d η h]

variable (T : D ⥤ C) [T.Full] [T.Faithful] {A : D}
  (e : EtaleFrame F U.vertexOpen (T.obj A))
  (d : EtaleFrame G (SiteMap.obj f U.vertexOpen) (T.obj A))
  (η : F ⟶ (siteMap f).op ⋙ G)
  (h : d.const (𝟙 _) = e.const (𝟙 _) ≫ η.app (op U.vertexOpen))

include h

omit [T.Faithful] in
theorem frameTransport_baseChange {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t)
    (x : (components.obj V.diagonal).obj s) :
    frameTransport V T (d.restrict (φ.diagonalBaseMap (op ⦋0⦌))) a x =
      frameTransport U T e a ((components.map φ.diagonal).app s x) := by
  let v : ConnectedComponents (V.diagonalOpen s).left := x
  have h₁ : (((diagonalOpens Y).obj V).map a ≫ V.firstVertexMap t) ≫
      φ.diagonalBaseMap (op ⦋0⦌) =
      φ.diagonalBaseMap s ≫ SiteMap.map f (((diagonalOpens X).obj U).map a ≫
        U.firstVertexMap t) := by
    erw [SiteMap.map_comp, Category.assoc, ← φ.diagonalBaseMap_naturality_assoc a]
    exact congrArg (((diagonalOpens Y).obj V).map a ≫ ·)
      (φ.diagonalBaseMap_naturality (PrincipalDescent.first t))
  have h₂ : V.firstVertexMap s ≫ φ.diagonalBaseMap (op ⦋0⦌) =
      φ.diagonalBaseMap s ≫ SiteMap.map f (U.firstVertexMap s) :=
    φ.diagonalBaseMap_naturality (PrincipalDescent.first s)
  refine congrArg (T.preimage (X := A) (Y := A)) ?_
  change d.coordinate d (𝟙 G)
    ((((diagonalOpens Y).obj V).map a ≫ V.firstVertexMap t) ≫ φ.diagonalBaseMap (op ⦋0⦌))
    (V.firstVertexMap s ≫ φ.diagonalBaseMap (op ⦋0⦌)) v = _
  erw [h₁, h₂, transition_siteUnit e d η h, φ.diagonalBaseMap_fst]
  rfl

/-- Base change of the frame gives the pullback of its local system. -/
theorem frameSystem_baseChange :
    frameSystem V T (d.restrict (φ.diagonalBaseMap (op ⦋0⦌))) =
      (frameSystem U T e).pullback (components.map φ.diagonal) := by
  apply ObjectProperty.FullSubcategory.ext
  exact Functor.hext (fun _ ↦ rfl) fun _ y g ↦ heq_of_eq
    (frameTransport_baseChange φ T e d η h g.unop.hom y.unop.val)

end EtaleFrame

end EtaleHomotopy
