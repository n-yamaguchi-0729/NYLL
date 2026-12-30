/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialOpens
public import Nyll.EtaleHomotopy.Descent.RefinementComplex

/-!
# Cochains of sections on simplicial hypercovers

The alternating complex of the diagonal combines the horizontal and
vertical simplicial structures. Its cohomology depends only on the
homotopy class of a refinement and comes with connecting morphisms
for short exact sequences of presheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {A : Type*} [Category* A] [Abelian A]
  (F : (EtaleOpen X)ᵒᵖ ⥤ A)

/-- The alternating complex of sections on the diagonal. -/
def sectionCochains : (SimplicialHypercover X)ᵒᵖ ⥤ CochainComplex A ℕ :=
  (diagonalOpens X ⋙ (SimplicialObject.whiskering _ _).obj F.rightOp ⋙
    alternatingFaceMapComplex _).op ⋙ HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)

variable {U V : SimplicialHypercover X}

theorem sectionCochains_X (U : SimplicialHypercover X) (n : ℕ) :
    ((sectionCochains F).obj (op U)).X n =
      F.obj (op ((levelInclusion X (op ⦋n⦌)).obj ((U.row (op ⦋n⦌)).levelOpen n))) := rfl

theorem sectionCochains_map_f (φ : U ⟶ V) (n : ℕ) :
    ((sectionCochains F).map φ.op).f n =
      F.map ((levelInclusion X (op ⦋n⦌)).map
        ((φ.down.app (op ⦋n⦌)).levels.app (op ⦋n⦌))).op := rfl

/-- A simplicial homotopy induces a homotopy on the complex of sections. -/
def sectionCochainsHomotopy {φ ψ : U ⟶ V} (H : Homotopy φ.down ψ.down) :
    _root_.Homotopy ((sectionCochains F).map φ.op) ((sectionCochains F).map ψ.op) :=
  (H.diagonalOpens.whiskerRight F.rightOp).toChainHomotopy.unop

variable {F} {G : (EtaleOpen X)ᵒᵖ ⥤ A}

/-- Change the coefficients on all diagonal sections. -/
def sectionCochainsMap (α : F ⟶ G) : sectionCochains F ⟶ sectionCochains G where
  app U := (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map (Functor.whiskerLeft
      ((diagonalOpens X).obj U.unop) α.rightOp)).op
  naturality _ _ f := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact α.naturality (((diagonalOpens X).map f.unop).app (op ⦋n⦌)).op

theorem sectionCochainsMap_app_f (α : F ⟶ G) (U : SimplicialHypercover X) (n : ℕ) :
    ((sectionCochainsMap α).app (op U)).f n =
      α.app (op ((levelInclusion X (op ⦋n⦌)).obj ((U.row (op ⦋n⦌)).levelOpen n))) := rfl

variable (X A)

/-- Diagonal section cochains vary functorially in the presheaf. -/
def sectionCochainsFunctor :
    ((EtaleOpen X)ᵒᵖ ⥤ A) ⥤ (SimplicialHypercover X)ᵒᵖ ⥤ CochainComplex A ℕ where
  obj F := sectionCochains F
  map α := sectionCochainsMap α
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (sectionCochainsFunctor X A).Additive where
  map_add {F G} f g := by
    apply NatTrans.ext
    funext U
    apply HomologicalComplex.Hom.ext
    funext n
    rfl

/-- Exactness and homotopy invariance of the complexes of diagonal sections. -/
def presheafRefinementComplex :
    RefinementComplex (homotopyRel X) ((EtaleOpen X)ᵒᵖ ⥤ A) A where
  functor := sectionCochainsFunctor X A
  exact hS U := HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    hS.map_of_exact ((evaluation _ _).obj (op
      ((levelInclusion X (op ⦋n⦌)).obj ((U.unop.row (op ⦋n⦌)).levelOpen n))))
  invariant F n {_ _} f g h := h.elim fun H ↦
    (sectionCochainsHomotopy F (φ := f) (ψ := g) H).homologyMap_eq n

end EtaleHomotopy.SimplicialHypercover
