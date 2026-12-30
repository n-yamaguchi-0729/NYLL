/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicTopology.SimplicialObject.Homotopy.Basic

/-!
# From a combinatorial simplicial homotopy to the cylinder

For the interval simplex with `i` initial zeros, restrict a prism map
along the face where the repeated vertex is removed. At an interior
cut either adjacent prism gives the same restriction. Choosing the
side away from the operator gives the four identities of Stacks 019L.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe w v u

namespace EtaleHomotopy

variable {C : Type u} [Category.{v} C] {X Y : SimplicialObject C} {f g : X ⟶ Y}
  (H : SimplicialObject.Homotopy f g)

private def intervalComponent (n : ℕ) (i : Fin (n + 2)) : X _⦋n⦌ ⟶ Y _⦋n⦌ :=
  Fin.cases (g.app (op ⦋n⦌)) (fun k => H.h k ≫ Y.δ k.succ) i

private theorem intervalComponent_succ (n : ℕ) (i : Fin (n + 1)) :
    intervalComponent H n i.succ = H.h i ≫ Y.δ i.succ := rfl

private theorem intervalComponent_castSucc (n : ℕ) (i : Fin (n + 1)) :
    intervalComponent H n i.castSucc = H.h i ≫ Y.δ i.castSucc := by
  cases i using Fin.cases with
  | zero => exact (H.h_zero_comp_δ_zero _).symm
  | succ i =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n => exact (H.h_succ_comp_δ_castSucc_succ i).symm

private theorem intervalComponent_last (n : ℕ) :
    intervalComponent H n (Fin.last (n + 1)) = f.app (op ⦋n⦌) :=
  H.h_last_comp_δ_last n

private theorem intervalComponent_face_gt (n : ℕ) (j : Fin (n + 2)) (i : Fin (n + 3))
    (hij : j.castSucc < i) :
    intervalComponent H (n + 1) i ≫ Y.δ j =
      X.δ j ≫ intervalComponent H n (i.pred (Fin.ne_zero_of_lt hij)) := by
  cases i using Fin.lastCases with
  | last =>
    rw [intervalComponent_last]
    change _ = X.δ j ≫ intervalComponent H n (Fin.last (n + 1))
    rw [intervalComponent_last, SimplicialObject.δ_naturality]
  | cast i =>
    cases i using Fin.cases with
    | zero => exact False.elim ((Fin.not_lt_zero _) hij)
    | succ k =>
      have hj : j ≤ k.castSucc := Fin.castSucc_lt_succ_iff.mp hij
      change intervalComponent H (n + 1) k.succ.castSucc ≫ Y.δ j =
        X.δ j ≫ intervalComponent H n k.castSucc
      rw [intervalComponent_castSucc, intervalComponent_castSucc, Category.assoc,
        Fin.castSucc_succ, Y.δ_comp_δ hj, H.h_succ_comp_δ_castSucc_of_lt_assoc _ _ hj]

private theorem intervalComponent_face_le (n : ℕ) (j : Fin (n + 2)) (i : Fin (n + 3))
    (hij : i ≤ j.castSucc) :
    intervalComponent H (n + 1) i ≫ Y.δ j =
      X.δ j ≫ intervalComponent H n
        (i.castPred (ne_of_lt (lt_of_le_of_lt hij (Fin.castSucc_lt_last j)))) := by
  cases i using Fin.cases with
  | zero => exact (SimplicialObject.δ_naturality g j).symm
  | succ i =>
    cases i using Fin.lastCases with
    | last => exact False.elim ((not_le.mpr (Fin.castSucc_lt_last j)) hij)
    | cast k =>
      have hj : k.castSucc < j := Fin.succ_le_castSucc_iff.mp hij
      have hj' : k.succ ≤ j := Fin.castSucc_le_castSucc_iff.mp hij
      change intervalComponent H (n + 1) k.castSucc.succ ≫ Y.δ j =
        X.δ j ≫ intervalComponent H n k.succ
      rw [intervalComponent_succ, intervalComponent_succ, Category.assoc,
        Fin.succ_castSucc, ← Y.δ_comp_δ hj', H.h_castSucc_comp_δ_succ_of_lt_assoc _ _ hj]

private theorem intervalComponent_degen_gt (n : ℕ) (j : Fin (n + 1)) (i : Fin (n + 2))
    (hij : j.castSucc < i) :
    intervalComponent H n i ≫ Y.σ j = X.σ j ≫ intervalComponent H (n + 1) i.succ := by
  cases i using Fin.cases with
  | zero => exact False.elim ((Fin.not_lt_zero _) hij)
  | succ i =>
    rw [intervalComponent_succ, intervalComponent_succ, Category.assoc,
      ← Y.δ_comp_σ_of_gt hij, H.h_comp_σ_castSucc_of_le_assoc _ _
        (Fin.castSucc_lt_succ_iff.mp hij)]

private theorem intervalComponent_degen_le (n : ℕ) (j : Fin (n + 1)) (i : Fin (n + 2))
    (hij : i ≤ j.castSucc) :
    intervalComponent H n i ≫ Y.σ j = X.σ j ≫ intervalComponent H (n + 1) i.castSucc := by
  cases i using Fin.lastCases with
  | last => exact False.elim ((not_le.mpr (Fin.castSucc_lt_last j)) hij)
  | cast i =>
    rw [intervalComponent_castSucc, intervalComponent_castSucc, Category.assoc,
      ← Y.δ_comp_σ_of_le hij, H.h_comp_σ_succ_of_lt_assoc _ _
        (Fin.castSucc_le_castSucc_iff.mp hij)]

include H in
/-- A Mathlib combinatorial homotopy yields an interval homotopy
whenever the coproducts defining the cylinder exist. -/
theorem exists_intervalHomotopy
    [∀ s, HasCoproduct fun _ : (Δ[1] : SSet.{w}).obj s => X.obj s] :
    ∃ h : X.copower (Δ[1] : SSet.{w}) ⟶ Y, SimplicialObject.IsHomotopy h f g := by
  apply (SimplicialObject.exists_isHomotopy_iff_exists_htpyRel f g).mpr
  exact ⟨intervalComponent H, fun _ => rfl, intervalComponent_last H,
    intervalComponent_face_gt H, intervalComponent_face_le H,
    intervalComponent_degen_gt H, intervalComponent_degen_le H⟩

end EtaleHomotopy
