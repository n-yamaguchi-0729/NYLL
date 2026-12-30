/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Restriction
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Simplicial cohomology with local coefficients

The cochain complex has a product of coefficient fibers over all
simplices in each degree. Its differential is the alternating sum of
restriction followed by transport. Compare Friedlander, *Étale Homotopy
of Simplicial Schemes*, pp. 49–50.
-/

@[expose] public section

open CategoryTheory Opposite Limits AlgebraicTopology
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] [Preadditive A] (L : LocalSystem X A)

/-- The simplicial cochain complex with this local coefficient system. -/
noncomputable def cochains : CochainComplex A ℕ :=
  (alternatingCofaceMapComplex A).obj L.cosimplicial

/-- On a simplex, the coboundary is the alternating sum of values on
the faces transported into the fiber of the simplex. -/
theorem cochains_d_eval {n : ℕ} (x : X _⦋n + 1⦌) :
    L.cochains.d n (n + 1) ≫ L.eval x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (L.eval (X.δ i x) ≫ L.transport (SimplexCategory.δ i) (y := x) rfl) := by
  change CochainComplex.of.d (fun k ↦ L.cosimplicial.obj ⦋k⦌)
    (AlternatingCofaceMapComplex.objD L.cosimplicial) n (n + 1) ≫ L.eval x = _
  erw [CochainComplex.of_d]
  unfold AlternatingCofaceMapComplex.objD
  erw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (L.sectionsMap_eval (SimplexCategory.δ i) (y := x) rfl)

variable [CategoryWithHomology A]

/-- The cohomology of a simplicial set with local coefficients. -/
noncomputable def cohomology (n : ℕ) : A := L.cochains.homology n

/-- Cohomology of objects over `X` with coefficients pulled back from
`X`, functorial in the coefficient system and in the object of the slice. -/
noncomputable def overCohomology (X : SSet.{u}) (A : Type s) [Category.{v} A]
    [HasProducts.{u} A] [Preadditive A] [CategoryWithHomology A] (n : ℕ) :
    LocalSystem X A ⥤ (Over X)ᵒᵖ ⥤ A :=
  overFunctor X A ⋙ (Functor.whiskeringRight _ _ _).obj
    (alternatingCofaceMapComplex A ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n)

/-- Evaluation on an object of the slice is cohomology of the domain
with the pulled-back system. -/
theorem overCohomology_obj_obj (n : ℕ) (U : Over X) :
    ((overCohomology X A n).obj L).obj (op U) =
      (L.pullback U.hom).cohomology n := rfl

/-- Cohomology on the smaller slice is obtained by precomposition. -/
theorem overCohomology_pullback (n : ℕ) (f : Y ⟶ X) :
    (overCohomology Y A n).obj (L.pullback f) =
      (Over.map f).op ⋙ (overCohomology X A n).obj L := by
  change (L.pullback f).over ⋙ _ = _
  rw [over_pullback]
  rfl

end EtaleHomotopy.LocalSystem
