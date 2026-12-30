/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.AffineChains
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Mesh

/-!
# Barycentric subdivision on the model simplex

The subdivided simplex is the cone from its barycenter over the subdivision
of the boundary. The same coning operation fills the cycles defining a
chain homotopy to the identity.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive Convexity
open scoped Simplicial

universe v s

namespace EtaleHomotopy.Subdivision

variable {C : Type s} [Category.{v} C] [Preadditive C] [HasCoproducts.{0} C] (R : C)

private theorem cone_cycle {n k : ℕ} (a : R ⟶ (chains R k).X (n + 1))
    (h : a ≫ (chains R k).d (n + 1) n = 0) :
    (a ≫ ConvexSpace.toSSet.cone (R := ℝ) StdSimplex.barycenter R (n + 1)) ≫
      (chains R k).d (n + 2) (n + 1) = a := by
  rw [Category.assoc, ConvexSpace.toSSet.cone_comp_d_eq_sub, comp_sub,
    Category.comp_id, ← Category.assoc, h, zero_comp, sub_zero]

private theorem cone_vertex {k : ℕ} (x : Affine 0 k) (y : Simplex k) :
    (affineSet k).ιChainComplex x ≫ ConvexSpace.toSSet.cone y R 0 ≫
      (chains R k).d 1 0 =
        (affineSet k).ιChainComplex x -
          (affineSet k).ιChainComplex (ConvexSpace.AffineMap.const y) := by
  have h : (affineSet k).δ 1 (x.cone y) = ConvexSpace.AffineMap.const y :=
    by
      apply StdSimplex.affineMap_ext
      intro i
      change Fin 1 at i
      rw [Subsingleton.elim i 0]
      change (x.cone y) (StdSimplex.map (1 : Fin 2).succAbove (.single 0)) = y
      rw [StdSimplex.map_single]
      exact x.cone_single_zero y
  rw [← Category.assoc, ConvexSpace.toSSet.ι_cone, SSet.ιChainComplex_d,
    Fin.sum_univ_two, ConvexSpace.toSSet.δ_zero, h]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]

/-- The subdivision chain of the standard simplex. -/
def sdModel (n : ℕ) : R ⟶ (chains R n).X n :=
  match n with
  | 0 => unitSimplex R 0
  | n + 1 => (sdModel n ≫ (faces R n).f n) ≫
      ConvexSpace.toSSet.cone StdSimplex.barycenter R n

/-- Subdivision commutes with the boundary on the model simplex. -/
theorem sdModel_d (n : ℕ) :
    sdModel R (n + 1) ≫ (chains R (n + 1)).d (n + 1) n =
      sdModel R n ≫ (faces R n).f n := by
  induction n with
  | zero =>
    simp only [sdModel, unitSimplex]
    rw [faces_f, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_smul, neg_smul, comp_add, comp_neg, SSet.ι_chainComplexMap_f,
      add_comp, neg_comp]
    simp only [Category.assoc]
    rw [cone_vertex R _ (StdSimplex.barycenter : Simplex 1),
      cone_vertex R _ (StdSimplex.barycenter : Simplex 1)]
    abel
  | succ n ih =>
    rw [sdModel]
    apply cone_cycle
    rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, ih,
      Category.assoc, faces_squared, comp_zero]

/-- Any subgroup containing all top-dimensional pieces also contains
their signed sum after applying a common morphism. -/
theorem sdModel_mem (n : ℕ) {B : C} (φ : (chains R n).X n ⟶ B)
    (H : AddSubgroup (R ⟶ B))
    (h : ∀ g : Affine n n, Piece g → (affineSet n).ιChainComplex g ≫ φ ∈ H) :
    sdModel R n ≫ φ ∈ H := by
  induction n with
  | zero => exact h _ Piece.zero
  | succ n ih =>
    rw [sdModel, faces_f, comp_sum, sum_comp, sum_comp]
    refine H.sum_mem fun i _ ↦ ?_
    rw [comp_zsmul, zsmul_comp, zsmul_comp, Category.assoc, Category.assoc]
    apply H.zsmul_mem
    apply ih
    intro g hg
    rw [SSet.ι_chainComplexMap_f_assoc, ConvexSpace.toSSet.ι_cone_assoc]
    exact h _ (hg.succ i)

/-- The homotopy chain from the identity to subdivision on each simplex. -/
def homotopyModel (n : ℕ) : R ⟶ (chains R n).X (n + 1) :=
  match n with
  | 0 => 0
  | n + 1 =>
    (unitSimplex R (n + 1) - sdModel R (n + 1) - homotopyModel n ≫ (faces R n).f (n + 1)) ≫
      ConvexSpace.toSSet.cone StdSimplex.barycenter R (n + 1)

/-- The boundary of the homotopy chain, with the face contributions subtracted. -/
theorem homotopyModel_d (n : ℕ) :
    homotopyModel R (n + 1) ≫ (chains R (n + 1)).d (n + 2) (n + 1) =
      unitSimplex R (n + 1) - sdModel R (n + 1) -
        homotopyModel R n ≫ (faces R n).f (n + 1) := by
  induction n with
  | zero =>
    rw [homotopyModel]
    apply cone_cycle
    rw [homotopyModel, zero_comp, sub_zero, sub_comp, unitSimplex_d, sdModel_d, sdModel, sub_self]
  | succ n ih =>
    rw [homotopyModel]
    apply cone_cycle
    rw [sub_comp, sub_comp, unitSimplex_d, sdModel_d, Category.assoc,
      HomologicalComplex.Hom.comm, ← Category.assoc, ih, sub_comp, sub_comp, Category.assoc,
      faces_squared, comp_zero, sub_zero, sub_self]

end EtaleHomotopy.Subdivision
