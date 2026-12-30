/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameBaseChange
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialCochains

/-!
# Base change of diagonal cochains

A map of hypercovers over a map of simplicial schemes acts on section
complexes with coefficients in any presheaf mapping to the direct image.
This operation commutes with changes of coefficients and with refinements.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : SimplicialObject Scheme.{u}} {f : Y ⟶ X}
  {C : Type*} [Category* C] {F F' : (EtaleOpen X)ᵒᵖ ⥤ C}
  {G G' : (EtaleOpen Y)ᵒᵖ ⥤ C}
  (η : F ⟶ (siteMap f).op ⋙ G)

/-- Section maps respect squares over base change. -/
theorem pullSectionSquare {Z Z' : EtaleOpen X} {W W' : EtaleOpen Y}
    {u : Z ⟶ Z'} {v : W ⟶ W'} {p : W ⟶ SiteMap.obj f Z} {q : W' ⟶ SiteMap.obj f Z'}
    (h : v ≫ q = p ≫ SiteMap.map f u) :
    F.map u.op ≫ η.app (op Z) ≫ G.map p.op =
      (η.app (op Z') ≫ G.map q.op) ≫ G.map v.op := by
  have a : F.map u.op ≫ η.app (op Z) = η.app (op Z') ≫ G.map (SiteMap.map f u).op :=
    η.naturality u.op
  erw [← Category.assoc, a, Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp,
    ← op_comp, ← op_comp, h]

namespace SimplicialHypercover.Hom

variable {U U' : SimplicialHypercover X} {V V' : SimplicialHypercover Y} (φ : V.Hom U f)
  [Abelian C]

/-- The pullback operation on section complexes, with a specified coefficient map. -/
def pullSectionCochains :
    (sectionCochains F).obj (op U) ⟶ (sectionCochains G).obj (op V) :=
  let p : (diagonalOpens Y).obj V ⋙ G.rightOp ⟶ (diagonalOpens X).obj U ⋙ F.rightOp :=
    { app := fun s ↦ (η.app (op (U.diagonalOpen s)) ≫ G.map (φ.diagonalBaseMap s).op).op
      naturality := fun _ _ a ↦ Quiver.Hom.unop_inj
        (pullSectionSquare η (φ.diagonalBaseMap_naturality a)).symm }
  (HomologicalComplex.unopFunctor C (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map p).op

theorem pullSectionCochains_f (n : ℕ) :
    (φ.pullSectionCochains η).f n =
      η.app (op (U.diagonalOpen (op ⦋n⦌))) ≫ G.map (φ.diagonalBaseMap (op ⦋n⦌)).op := rfl

theorem pullSectionCochains_comm (η' : F' ⟶ (siteMap f).op ⋙ G')
    (l : F ⟶ F') (r : G ⟶ G')
    (h : l ≫ η' = η ≫ Functor.whiskerLeft (siteMap f).op r) :
    (sectionCochainsMap l).app (op U) ≫ φ.pullSectionCochains η' =
      φ.pullSectionCochains η ≫ (sectionCochainsMap r).app (op V) := by
  apply HomologicalComplex.Hom.ext
  funext n
  let s := op ⦋n⦌
  have a : l.app (op (U.diagonalOpen s)) ≫ η'.app (op (U.diagonalOpen s)) =
      η.app (op (U.diagonalOpen s)) ≫ r.app (op (SiteMap.obj f (U.diagonalOpen s))) :=
    NatTrans.congr_app h _
  change l.app _ ≫ η'.app _ ≫ G'.map _ = (η.app _ ≫ G.map _) ≫ r.app _
  erw [← Category.assoc, a, Category.assoc, Category.assoc, r.naturality]
  rfl

variable (ψ : V'.Hom U' f) (i : V ⟶ V') (j : U ⟶ U')
  (h : i.down.diagonal ≫ ψ.diagonal = φ.diagonal ≫ j.down.diagonal)

include h

omit [Abelian C] in
theorem diagonalBaseMap_square (s : SimplexCategoryᵒᵖ) :
    ((diagonalOpens Y).map i).app s ≫ ψ.diagonalBaseMap s =
      φ.diagonalBaseMap s ≫ SiteMap.map f (((diagonalOpens X).map j).app s) := by
  let p := ((diagonalOpens X).map j).app s
  refine EtaleOpen.hom_ext rfl (SiteMap.hom_ext f ?_ ?_)
  · exact (Category.assoc _ _ _).trans
      (((congrArg (i.down.diagonal.app s ≫ ·) (ψ.diagonalBaseMap_fst s)).trans
        (NatTrans.congr_app h s)).trans
          (((congrArg ((φ.diagonalBaseMap s).left ≫ ·) (SiteMap.map_fst f p)).trans
            (φ.diagonalBaseMap_fst_assoc s p.left)).symm.trans (Category.assoc _ _ _).symm))
  · have b : i.down.diagonal.app s ≫ V'.augmentation.app s = V.augmentation.app s :=
      (NatTrans.congr_app i.down.diagonal_augmentation s).trans (Category.comp_id _)
    have c : V.augmentation.app s ≫ Y.map p.base = V.augmentation.app s :=
      (congrArg (V.augmentation.app s ≫ ·) (Y.map_id s)).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).trans
      (((congrArg (i.down.diagonal.app s ≫ ·) (ψ.diagonalBaseMap_snd s)).trans b).trans
        (((congrArg ((φ.diagonalBaseMap s).left ≫ ·) (SiteMap.map_snd f p)).trans
          ((φ.diagonalBaseMap_snd_assoc s (Y.map p.base)).trans c)).symm.trans
            (Category.assoc _ _ _).symm))

theorem pullSectionCochains_naturality :
    (sectionCochains F).map j.op ≫ φ.pullSectionCochains η =
      ψ.pullSectionCochains η ≫ (sectionCochains G).map i.op := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact pullSectionSquare η (φ.diagonalBaseMap_square ψ i j h (op ⦋n⦌))

end SimplicialHypercover.Hom

end EtaleHomotopy
