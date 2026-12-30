/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ConstantSheaf
public import Nyll.EtaleHomotopy.Comparison.Lift
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialCochains
public import Nyll.EtaleHomotopy.Pro.Cohomology.Evaluation

/-!
# Component functions and cochains with constant coefficients

A cochain on the simplicial set of components of the diagonal is
a section of the constant sheaf on its diagonal open. Evaluating at
each simplex identifies both the face differential and refinement maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}}

/-- The differential of section cochains is the alternating sum of restrictions. -/
theorem SimplicialHypercover.sectionCochains_d (F : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1})
    (U : SimplicialHypercover X) (n : ℕ) :
    ((sectionCochains F).obj (op U)).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map (((diagonalOpens X).obj U).δ i).op := by
  change (((alternatingFaceMapComplex _).obj
    ((diagonalOpens X).obj U ⋙ F.rightOp)).d (n + 1) n).unop = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, unop_sum]
  rfl

namespace Comparison

open SimplicialHypercover

variable (M : Ab.{u}) (U : SimplicialHypercover X)

/-- Lifted simplicial cochains on components identify degreewise with
sections of the component function sheaf. -/
def constantDegreeIso (n : ℕ) :
    liftAb.obj (((simplicialCochains M).obj (op (components.obj U.diagonal))).X n) ≅
      ((sectionCochains (componentSections X (liftAb.obj M))).obj (op U)).X n :=
  liftedFanIso (π := cochainEval M (components.obj U.diagonal))
    (cochainFanIsLimit M (components.obj U.diagonal) n)

/-- Evaluate a section on an individual connected component. -/
def componentEval {n : ℕ} (x : (components.obj U.diagonal) _⦋n⦌) :
    ((sectionCochains (componentSections X (liftAb.obj M))).obj (op U)).X n ⟶ liftAb.obj M :=
  functionEval (fun _ ↦ liftAb.obj M) x

theorem componentEval_ext {n : ℕ} {A : Ab.{u + 1}}
    {f g : A ⟶ ((sectionCochains (componentSections X (liftAb.obj M))).obj (op U)).X n}
    (h : ∀ x, f ≫ componentEval M U x = g ≫ componentEval M U x) : f = g :=
  Fan.IsLimit.hom_ext (functionFanIsLimit
    (fun _ : (components.obj U.diagonal) _⦋n⦌ ↦ liftAb.obj M)) f g h

@[reassoc]
theorem constantDegreeIso_hom_eval {n : ℕ} (x : (components.obj U.diagonal) _⦋n⦌) :
    (constantDegreeIso M U n).hom ≫ componentEval M U x =
      liftAb.map (cochainEval M (components.obj U.diagonal) x) :=
  liftedFanIso_hom_eval (π := cochainEval M (components.obj U.diagonal))
    (cochainFanIsLimit M (components.obj U.diagonal) n) x

/-- Evaluate a coboundary of component functions on a simplex. -/
theorem componentCochains_d_eval {n : ℕ} (x : (components.obj U.diagonal) _⦋n + 1⦌) :
    ((sectionCochains (componentSections X (liftAb.obj M))).obj (op U)).d n (n + 1) ≫
      componentEval M U x =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
          componentEval M U ((components.obj U.diagonal).δ i x) := by
  erw [sectionCochains_d, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp]
  rfl

theorem constantDegreeIso_comm (n : ℕ) :
    liftAb.map (((simplicialCochains M).obj (op (components.obj U.diagonal))).d n (n + 1)) ≫
      (constantDegreeIso M U (n + 1)).hom =
        (constantDegreeIso M U n).hom ≫
          ((sectionCochains (componentSections X (liftAb.obj M))).obj (op U)).d n (n + 1) := by
  refine componentEval_ext M U fun x ↦ ?_
  rw [Category.assoc, Category.assoc, constantDegreeIso_hom_eval, ← Functor.map_comp,
    simplicialCochains_d_eval, componentCochains_d_eval, Functor.map_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Functor.map_zsmul, Preadditive.comp_zsmul, constantDegreeIso_hom_eval]

/-- Identification of the alternating cochain complexes at one hypercover. -/
def constantCochainsIso :
    liftedCochains.obj ((simplicialCochains M).obj (op (components.obj U.diagonal))) ≅
      (sectionCochains (componentSections X (liftAb.obj M))).obj (op U) :=
  HomologicalComplex.Hom.isoOfComponents (constantDegreeIso M U) fun i j h ↦ by
    change i + 1 = j at h
    subst j
    exact (constantDegreeIso_comm M U i).symm

variable {U} {V : SimplicialHypercover X}

/-- The comparison preserves pullback along each refinement. -/
@[reassoc]
theorem constantCochainsIso_naturality (φ : U ⟶ V) :
    liftedCochains.map ((simplicialCochains M).map (components.map φ.down.diagonal).op) ≫
      (constantCochainsIso M U).hom =
        (constantCochainsIso M V).hom ≫
          (sectionCochains (componentSections X (liftAb.obj M))).map φ.op := by
  apply HomologicalComplex.Hom.ext
  funext n
  refine componentEval_ext M U (n := n) fun x ↦ ?_
  let f := components.map φ.down.diagonal
  let g := ((simplicialCochains M).map f.op).f n
  let r := ((sectionCochains (componentSections X (liftAb.obj M))).map φ.op).f n
  have h : r ≫ componentEval M U x =
      componentEval M V (f.app _ x) := rfl
  change (liftAb.map g ≫ (constantDegreeIso M U n).hom) ≫ componentEval M U x =
    ((constantDegreeIso M V n).hom ≫ r) ≫ componentEval M U x
  erw [Category.assoc, Category.assoc, constantDegreeIso_hom_eval, ← Functor.map_comp,
    simplicialCochains_map_eval M f x, h, constantDegreeIso_hom_eval]

end Comparison

end EtaleHomotopy
