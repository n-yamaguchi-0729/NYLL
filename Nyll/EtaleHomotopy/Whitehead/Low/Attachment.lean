/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Prescribed fillings on a relative skeleton

A family of compatible fillers for the new simplices extends a map over
one step of the relative skeleton. The pushout construction gives both
the restriction equation and the exact value on every new cell.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

variable {A B K : SSet.{u}} {i : A ⟶ B} {d : ℕ}

/-- Regard a simplex as a simplex of the relative skeleton containing its dimension. -/
def skeletonSimplex (i : A ⟶ B) (x : B _⦋d⦌) :
    (skeletonOfMono i (d + 1) : SSet) _⦋d⦌ :=
  ⟨x, by
    rw [skeletonOfMono_obj_eq_top i (Nat.lt_succ_self d)]
    exact Set.mem_univ _⟩

@[simp]
theorem skeletonSimplex_val (i : A ⟶ B) (x : B _⦋d⦌) :
    (skeletonSimplex i x).val = x := rfl

/-- The characteristic map of a newly attached cell takes the identity
simplex to the inclusion of its defining simplex. -/
theorem skeletonSimplex_cell (c : Cell i d) :
    SSet.yonedaEquiv (c.ιSigmaStdSimplex ≫ b i d) = skeletonSimplex i c.simplex := by
  apply Subtype.ext
  rw [Subcomplex.yonedaEquiv_coe, Category.assoc, c.ι_b_ι]
  exact SSet.yonedaEquiv.apply_symm_apply _

/-- The attaching map takes each face to the same face in the previous skeleton. -/
theorem skeletonSimplex_face (c : Cell i (d + 1)) (j : Fin (d + 2)) :
    SSet.yonedaEquiv (boundary.ι j ≫ c.ιSigmaBoundary ≫ t i (d + 1)) =
      skeletonSimplex i (B.δ j c.simplex) := by
  apply Subtype.ext
  rw [Subcomplex.yonedaEquiv_coe, Category.assoc, Category.assoc, c.ι_t_ι_eq_ι_l_b_ι,
    c.ι_b_ι, boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp]
  exact congrArg (B.δ j) (SSet.yonedaEquiv.apply_symm_apply _)

/-- Glue a prescribed family of fillers along the boundary inclusions. -/
theorem exists_attach (g : (skeletonOfMono i d : SSet) ⟶ K)
    (y : Cell i d → K _⦋d⦌)
    (hy : ∀ c, ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm (y c) = c.ιSigmaBoundary ≫ t i d ≫ g) :
    ∃ h : (skeletonOfMono i (d + 1) : SSet) ⟶ K, r i d ≫ h = g ∧
      ∀ c, c.ιSigmaStdSimplex ≫ b i d ≫ h = SSet.yonedaEquiv.symm (y c) := by
  let k : sigmaStdSimplex i d ⟶ K := Sigma.desc (fun c ↦ SSet.yonedaEquiv.symm (y c))
  have w : t i d ≫ g = l i d ≫ k := by
    apply Sigma.hom_ext
    intro c
    change c.ιSigmaBoundary ≫ t i d ≫ g = c.ιSigmaBoundary ≫ l i d ≫ k
    rw [c.ι_l_assoc, ← hy]
    exact congrArg (∂Δ[d].ι ≫ ·)
      (Sigma.ι_comp_desc (f := fun _ : Cell i d ↦ Δ[d])
        (fun z ↦ SSet.yonedaEquiv.symm (y z)) c).symm
  refine ⟨(isPushout i d).desc g k w, (isPushout i d).inl_desc _ _ _, fun c ↦ ?_⟩
  rw [(isPushout i d).inr_desc]
  exact Sigma.ι_comp_desc _ _

/-- The extension of a compatible family has exactly the prescribed values. -/
theorem exists_attach_values (g : (skeletonOfMono i d : SSet) ⟶ K)
    (y : Cell i d → K _⦋d⦌)
    (hy : ∀ c, ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm (y c) = c.ιSigmaBoundary ≫ t i d ≫ g) :
    ∃ h : (skeletonOfMono i (d + 1) : SSet) ⟶ K, r i d ≫ h = g ∧
      ∀ c, h.app _ (skeletonSimplex i c.simplex) = y c := by
  obtain ⟨h, e, hv⟩ := exists_attach g y hy
  refine ⟨h, e, fun c ↦ ?_⟩
  rw [← skeletonSimplex_cell c, ← SSet.yonedaEquiv_comp, Category.assoc, hv,
    Equiv.apply_symm_apply]

/-- A prescribed family of vertices always extends the map on the initial skeleton. -/
theorem exists_attach_zero (g : (skeletonOfMono i 0 : SSet) ⟶ K)
    (y : Cell i 0 → K _⦋0⦌) :
    ∃ h : (skeletonOfMono i 1 : SSet) ⟶ K, r i 0 ≫ h = g ∧
      ∀ c, h.app _ (skeletonSimplex i c.simplex) = y c :=
  exists_attach_values g y (fun _ ↦ boundary.hom_ext₀)

/-- Prescribe a simplex for each new cell by specifying its faces on the
preceding skeleton. -/
theorem exists_attach_faces (g : (skeletonOfMono i (d + 1) : SSet) ⟶ K)
    (y : Cell i (d + 1) → K _⦋d + 1⦌)
    (hy : ∀ c (j : Fin (d + 2)), K.δ j (y c) =
      g.app _ (skeletonSimplex i (B.δ j c.simplex))) :
    ∃ h : (skeletonOfMono i (d + 2) : SSet) ⟶ K, r i (d + 1) ≫ h = g ∧
      ∀ c, h.app _ (skeletonSimplex i c.simplex) = y c := by
  refine exists_attach_values g y fun c ↦ boundary.hom_ext fun j ↦ ?_
  apply SSet.yonedaEquiv.injective
  rw [boundary.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hy,
    ← skeletonSimplex_face, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc]

end EtaleHomotopy.Whitehead
