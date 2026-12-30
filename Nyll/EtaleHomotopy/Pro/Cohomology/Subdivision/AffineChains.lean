/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Simplex

/-!
# Affine chains on the standard simplex

The simplex dimension and the chain degree give two commuting directions.
The alternating sum of the inclusions of faces gives a differential in
the first direction. On the identity simplex it agrees with the usual
chain boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive Convexity
open scoped Simplicial

universe v s

namespace EtaleHomotopy.Subdivision

/-- Affine simplices in the standard simplex, with their simplicial structure. -/
abbrev affineSet (n : ℕ) : SSet.{0} := ConvexSpace.toSSet ℝ (Simplex n)

/-- Affine simplices are covariant in the indexing ordinal of their target. -/
def affineCosimplicial : CosimplicialObject SSet.{0} where
  obj n := affineSet n.len
  map f := (StdSimplex.affineMap (R := ℝ) f).toSSetMap
  map_id n := by
    change (StdSimplex.affineMap (R := ℝ) (id : Fin (n.len + 1) → _)).toSSetMap = _
    rw [StdSimplex.affineMap_id]
    rfl
  map_comp f g := by
    have e : StdSimplex.affineMap (R := ℝ) (f ≫ g) =
        (StdSimplex.affineMap g).comp (StdSimplex.affineMap f) :=
      ConvexSpace.AffineMap.ext (StdSimplex.map_comp' f g)
    rw [e]
    rfl

variable {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] (R : C)

/-- The chains of affine simplices with coefficients in `R`. -/
abbrev chains (n : ℕ) := (affineSet n).chainComplex R

/-- The alternating sum of the maps on chains induced by including all faces. -/
def faces (n : ℕ) : chains R n ⟶ chains R (n + 1) :=
  AlgebraicTopology.AlternatingCofaceMapComplex.objD
    (affineCosimplicial ⋙ (SSet.chainComplexFunctor C).obj R) n

/-- Taking the alternating coface map twice gives zero in each chain degree. -/
theorem faces_squared (n m : ℕ) : (faces R n).f m ≫ (faces R (n + 1)).f m = 0 := by
  have h : faces R n ≫ faces R (n + 1) = 0 :=
    AlgebraicTopology.AlternatingCofaceMapComplex.d_squared
      (affineCosimplicial ⋙ (SSet.chainComplexFunctor C).obj R) n
  rw [← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f_apply]

/-- The explicit formula for the coface map. -/
theorem faces_f (n m : ℕ) :
    (faces R n).f m =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (SSet.chainComplexMap (face i).toSSetMap R).f m := by
  unfold faces AlgebraicTopology.AlternatingCofaceMapComplex.objD
  change HomologicalComplex.Hom.fAddMonoidHom m (∑ i, _) = _
  rw [map_sum]
  rfl

/-- The generator given by the identity affine simplex. -/
def unitSimplex (n : ℕ) : R ⟶ (chains R n).X n :=
  (affineSet n).ιChainComplex (ConvexSpace.AffineMap.id _)

/-- The boundary of the identity simplex is the alternating sum of its faces. -/
theorem unitSimplex_d (n : ℕ) :
    unitSimplex R (n + 1) ≫ (chains R (n + 1)).d (n + 1) n =
      unitSimplex R n ≫ (faces R n).f n := by
  rw [unitSimplex, SSet.ιChainComplex_d, faces_f, comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unitSimplex, comp_zsmul, SSet.ι_chainComplexMap_f]
  rfl

end EtaleHomotopy.Subdivision
