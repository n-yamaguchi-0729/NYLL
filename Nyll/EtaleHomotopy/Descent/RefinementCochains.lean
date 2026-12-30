/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementLevels
public import Mathlib.Algebra.Homology.Opposite

/-!
# Cohomology of sections on the homotopy category of hypercovers

For a presheaf `F`, the cochains on `U` are the alternating complex
of the groups `F(Uₙ)`. A homotopy of refinements gives a cochain
homotopy of the pullbacks. Hence the cohomology diagram used in
Friedlander's Theorem 3.8 factors through `HR`, naturally in `F`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : Scheme.{u}} {A : Type*} [Category* A] [Preadditive A]
  (F : X.Etaleᵒᵖ ⥤ A)

namespace Hypercover

/-- The alternating complex of presheaf sections, contravariant in refinements. -/
def sectionCochains : (Hypercover X)ᵒᵖ ⥤ CochainComplex A ℕ :=
  (levelsFunctor X ⋙ (SimplicialObject.whiskering _ _).obj F.rightOp ⋙
    alternatingFaceMapComplex _).op ⋙ HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)

variable {U V : Hypercover X}

/-- The cochains in degree `n` are the sections on the corresponding level. -/
theorem sectionCochains_X (U : Hypercover X) (n : ℕ) :
    ((sectionCochains F).obj (op U)).X n = F.obj (op (U.levelOpen n)) := rfl

/-- The differential is the alternating sum of the pullbacks along the face maps. -/
theorem sectionCochains_d (U : Hypercover X) (n : ℕ) :
    ((sectionCochains F).obj (op U)).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map (U.levels.δ i).op := by
  change (((alternatingFaceMapComplex _).obj (U.levels ⋙ F.rightOp)).d (n + 1) n).unop = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, unop_sum]
  rfl

/-- Refinement acts by pulling back along the given level maps. -/
theorem sectionCochains_map_f (φ : U ⟶ V) (n : ℕ) :
    ((sectionCochains F).map φ.op).f n = F.map (φ.down.levels.app (op ⦋n⦌)).op := rfl

/-- Homotopic refinements yield homotopic cochain pullbacks. -/
def sectionCochainsHomotopy {φ ψ : U ⟶ V} (H : EtaleDiagram.Homotopy φ.down ψ.down) :
    Homotopy ((sectionCochains F).map φ.op) ((sectionCochains F).map ψ.op) :=
  (H.levels.whiskerRight F.rightOp).toChainHomotopy.unop

variable {F} {G : X.Etaleᵒᵖ ⥤ A}

/-- Change the coefficient presheaf in the entire diagram of section cochains. -/
def sectionCochainsMap (α : F ⟶ G) : sectionCochains F ⟶ sectionCochains G where
  app U := (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex _).map (Functor.whiskerLeft U.unop.levels α.rightOp)).op
  naturality _ _ f := by
    ext n
    exact α.naturality (f.unop.down.levels.app (op ⦋n⦌)).op

theorem sectionCochainsMap_app_f (α : F ⟶ G) (U : Hypercover X) (n : ℕ) :
    ((sectionCochainsMap α).app (op U)).f n = α.app (op (U.levelOpen n)) := rfl

/-- The section complexes form a functor of the coefficient presheaf. -/
def sectionCochainsFunctor (X : Scheme.{u}) (A : Type*) [Category* A] [Preadditive A] :
    (X.Etaleᵒᵖ ⥤ A) ⥤ (Hypercover X)ᵒᵖ ⥤ CochainComplex A ℕ where
  obj F := sectionCochains F
  map α := sectionCochainsMap α
  map_id _ := rfl
  map_comp _ _ := rfl

end Hypercover

namespace HR

variable [CategoryWithHomology A] (n : ℕ)

/-- Cohomology of the complex of sections on the homotopy category of hypercovers. -/
def sectionCohomology : (HR X)ᵒᵖ ⥤ A :=
  (CategoryTheory.Quotient.lift (Hypercover.homotopyRel X)
    (Hypercover.sectionCochains F ⋙ HomologicalComplex.homologyFunctor _ _ n).rightOp
    (fun _ _ φ ψ h ↦ h.elim fun H ↦ congrArg Quiver.Hom.op
      ((Hypercover.sectionCochainsHomotopy F (φ := φ) (ψ := ψ) H).homologyMap_eq n))).leftOp

/-- Evaluation on a hypercover recovers the cohomology of its section complex. -/
theorem sectionCohomology_obj (U : Hypercover X) :
    (sectionCohomology F n).obj (op (obj U)) =
      ((Hypercover.sectionCochains F).obj (op U)).homology n := rfl

/-- The action of a homotopy class can be computed using any representative. -/
theorem sectionCohomology_map {U V : Hypercover X} (φ : U ⟶ V) :
    (sectionCohomology F n).map ((quotient X).map φ).op =
      HomologicalComplex.homologyMap ((Hypercover.sectionCochains F).map φ.op) n := rfl

variable {F} {G : X.Etaleᵒᵖ ⥤ A}

/-- A change of coefficients commutes with pullback along homotopy classes. -/
def sectionCohomologyMap (α : F ⟶ G) : sectionCohomology F n ⟶ sectionCohomology G n :=
  (CategoryTheory.Quotient.natTransLift (Hypercover.homotopyRel X)
    (F := (sectionCohomology G n).rightOp) (G := (sectionCohomology F n).rightOp)
    (Functor.whiskerRight (Hypercover.sectionCochainsMap α)
      (HomologicalComplex.homologyFunctor _ _ n)).rightOp).leftOp

theorem sectionCohomologyMap_app (α : F ⟶ G) (U : Hypercover X) :
    (sectionCohomologyMap n α).app (op (obj U)) =
      HomologicalComplex.homologyMap ((Hypercover.sectionCochainsMap α).app (op U)) n := rfl

/-- The cohomology diagrams on homotopy classes vary functorially in the coefficients. -/
def sectionCohomologyFunctor (X : Scheme.{u}) (A : Type*) [Category* A] [Preadditive A]
    [CategoryWithHomology A] (n : ℕ) : (X.Etaleᵒᵖ ⥤ A) ⥤ (HR X)ᵒᵖ ⥤ A where
  obj F := sectionCohomology F n
  map α := sectionCohomologyMap n α
  map_id F := by
    apply NatTrans.ext
    funext U
    exact HomologicalComplex.homologyMap_id ((Hypercover.sectionCochains F).obj (op U.unop.as)) n
  map_comp α β := by
    apply NatTrans.ext
    funext U
    exact HomologicalComplex.homologyMap_comp
      ((Hypercover.sectionCochainsMap α).app (op U.unop.as))
      ((Hypercover.sectionCochainsMap β).app (op U.unop.as)) n

end HR

end EtaleHomotopy
