/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Simultaneous separation and a uniformizing linear form

The same Vandermonde bound counts failures in the second order filtration
of the function field and collisions in the scalar field. No separate root
count is needed for the scalar conditions.
-/

@[expose] public section

namespace AlgebraicCurves.Places.Proofs.Place_exists_uniformizing_separating_form

open AlgebraicCurve

namespace AlgebraicCurve.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Functions whose order at the given place is bounded below. -/
def mwALGN_ordGe (v : Place k F) (m : ℤ) : Submodule k F where
  carrier := {x | x = 0 ∨ m ≤ v.ord x}
  zero_mem' := .inl rfl
  add_mem' := by
    intro x y hx hy
    exact v.add_order_bound hx hy
  smul_mem' c x hx := by
    change x = 0 ∨ m ≤ v.ord x at hx
    change c • x = 0 ∨ m ≤ v.ord (c • x)
    rcases eq_or_ne c 0 with rfl | nz
    · exact .inl (zero_smul _ _)
    rw [v.ord_smul_of_ne_zero nz]
    exact hx.imp_left (fun h => by rw [h, smul_zero])

theorem mwALGN_mem_ordGe_iff (v : Place k F) (m : ℤ) (x : F) :
    x ∈ mwALGN_ordGe v m ↔ x = 0 ∨ m ≤ v.ord x := by
  rfl

theorem mwALGN_mem_of_forall_sum_pow_smul_mem (W : Submodule k F) {m : ℕ}
    (z : Fin (m + 1) → F) (θ : Fin (m + 1) → k) (hθ : Function.Injective θ)
    (h : ∀ l, (∑ i : Fin (m + 1), θ l ^ (i : ℕ) • z i) ∈ W) (i : Fin (m + 1)) : z i ∈ W := by
  classical
  let A := Matrix.vandermonde θ
  have invertible : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hθ)
  have rows (j : Fin (m + 1)) :
      (∑ l, A⁻¹ i l * θ l ^ j.val) = if i = j then 1 else 0 := by
    change (∑ l, A⁻¹ i l * A l j) = _
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul A invertible, Matrix.one_apply]
  have mem : (∑ l, A⁻¹ i l • (∑ j : Fin (m + 1), θ l ^ j.val • z j)) ∈ W :=
    W.sum_mem fun l _ => W.smul_mem _ (h l)
  simp only [Finset.smul_sum, smul_smul] at mem
  rw [Finset.sum_comm] at mem
  simpa only [← Finset.sum_smul, rows, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] using mem

private theorem exceptional_bound {n a : ℕ} {θ : Fin a → k} (inj : Function.Injective θ)
    (W : Submodule k F) (b : F) (z : Fin n → F)
    (nontrivial : b ∈ W → (∀ i, z i ∈ W) → False)
    (S : Finset (Fin a))
    (bad : ∀ s ∈ S, b + ∑ i, θ s ^ (i.val + 1) • z i ∈ W) : S.card ≤ n := by
  by_contra! large
  obtain ⟨T, sub, card⟩ := Finset.exists_subset_card_eq (show n + 1 ≤ S.card from large)
  let e := (T.equivFinOfCardEq card).symm
  let row : Fin (n + 1) → F := Fin.cons b z
  have evaluations (l : Fin (n + 1)) :
      (∑ i : Fin (n + 1), θ (e l) ^ i.val • row i) ∈ W := by
    simpa only [Fin.sum_univ_succ, row, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
      pow_zero, one_smul] using bad (e l) (sub (e l).property)
  have all := mwALGN_mem_of_forall_sum_pow_smul_mem W row (fun l => θ (e l))
    (inj.comp (Subtype.val_injective.comp e.injective)) evaluations
  apply nontrivial
  · simpa only [row, Fin.cons_zero] using all 0
  · intro i
    simpa only [row, Fin.cons_succ] using all i.succ

end AlgebraicCurve.Place

open Place_exists_uniformizing_separating_form.AlgebraicCurve.Place in
theorem _root_.AlgebraicCurve.Place.exists_uniformizing_separating_form
    {k F : Type*} [Field k] [Field F] [Algebra k F]
    (v : Place k F) {j : F} {n : ℕ} (β : Fin n → F)
    (cv : k) (hcv : 0 < v.ord (j - algebraMap k F cv))
    (βv : Fin n → k)
    (hβv : ∀ i, β i = algebraMap k F (βv i) ∨ 0 < v.ord (β i - algebraMap k F (βv i)))
    (hU1 : v.ord (j - algebraMap k F cv) = 1 ∨ ∃ i, v.ord (β i - algebraMap k F (βv i)) = 1)
    {r : ℕ} (pt : Fin r → Place k F) (cpt : Fin r → k) (βpt : Fin r → Fin n → k)
    (hS1 : ∀ t, pt t ≠ v → cpt t ≠ cv ∨ βpt t ≠ βv)
    {a : ℕ} (θ : Fin a → k) (hθ : Function.Injective θ) (ha : n * (r + 1) < a) :
    ∃ s : Fin a,
      v.ord ((j + ∑ i : Fin n, algebraMap k F (θ s ^ (i.val + 1)) * β i)
          - algebraMap k F (cv + ∑ i : Fin n, θ s ^ (i.val + 1) * βv i)) = 1 ∧
      ∀ t, pt t ≠ v →
        cpt t + ∑ i : Fin n, θ s ^ (i.val + 1) * βpt t i
          ≠ cv + ∑ i : Fin n, θ s ^ (i.val + 1) * βv i := by
  classical
  let b := j - algebraMap k F cv
  let z (i : Fin n) := β i - algebraMap k F (βv i)
  let form (s : Fin a) := b + ∑ i : Fin n, θ s ^ (i.val + 1) • z i
  let W := mwALGN_ordGe v 2
  let first := Finset.univ.filter fun s => form s ∈ W
  have atMost : first.card ≤ n := by
    refine exceptional_bound hθ W b z ?_ first (fun _ h => (Finset.mem_filter.mp h).2)
    intro hb hz
    have exclude (x : F) (mem : x ∈ W) (one : v.ord x = 1) : False := by
      rcases (mwALGN_mem_ordGe_iff v 2 x).mp mem with rfl | high
      · exact zero_ne_one (v.ord_zero.symm.trans one)
      · omega
    rcases hU1 with one | ⟨i, one⟩
    · exact exclude b hb one
    · exact exclude (z i) (hz i) one
  let value (s : Fin a) (c : k) (y : Fin n → k) :=
    c + ∑ i : Fin n, θ s ^ (i.val + 1) * y i
  let collision (t : Fin r) := Finset.univ.filter fun s =>
    pt t ≠ v ∧ value s (cpt t) (βpt t) = value s cv βv
  have count (t : Fin r) : (collision t).card ≤ n := by
    by_cases same : pt t = v
    · simp only [collision, same, ne_eq, not_true_eq_false, false_and, Finset.filter_false,
        Finset.card_empty, Nat.zero_le]
    refine exceptional_bound hθ (⊥ : Submodule k k) (cpt t - cv)
      (fun i => βpt t i - βv i) ?_ (collision t) ?_
    · intro h hz
      apply (hS1 t same).elim
      · exact fun ne => ne (sub_eq_zero.mp ((Submodule.mem_bot _).mp h))
      · exact fun ne => ne (funext fun i => sub_eq_zero.mp ((Submodule.mem_bot _).mp (hz i)))
    · intro s hs
      have eq := (Finset.mem_filter.mp hs).2.2
      unfold value at eq
      rw [Submodule.mem_bot]
      simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      exact (add_sub_add_comm _ _ _ _).symm.trans (sub_eq_zero.mpr eq)
  have few : (first ∪ Finset.univ.biUnion collision).card < (Finset.univ : Finset
    (Fin a)).card := by
    apply lt_of_le_of_lt (Finset.card_union_le _ _)
    apply lt_of_le_of_lt (add_le_add atMost
      (Finset.card_biUnion_le_card_mul _ _ _ (fun t _ => count t)))
    rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    rwa [Nat.mul_add, Nat.mul_one, Nat.mul_comm n r, Nat.add_comm] at ha
  obtain ⟨s, _, good⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  refine ⟨s, ?_, ?_⟩
  · have exactForm : (j + ∑ i : Fin n, algebraMap k F (θ s ^ (i.val + 1)) * β i)
        - algebraMap k F (cv + ∑ i : Fin n, θ s ^ (i.val + 1) * βv i) = form s := by
      simp only [form, b, z, Algebra.smul_def, map_add, map_sum, map_mul, mul_sub,
        Finset.sum_sub_distrib]
      exact add_sub_add_comm _ _ _ _
    rw [exactForm]
    have lower : form s ∈ mwALGN_ordGe v 1 := by
      unfold form
      apply Submodule.add_mem
      · exact (mwALGN_mem_ordGe_iff v 1 b).mpr (.inr hcv)
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      exact (mwALGN_mem_ordGe_iff v 1 (z i)).mpr ((hβv i).imp_left sub_eq_zero.mpr)
    have upper : form s ∉ W := fun h => good
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩))
    rw [mwALGN_mem_ordGe_iff] at lower
    change form s ∉ mwALGN_ordGe v 2 at upper
    rw [mwALGN_mem_ordGe_iff] at upper
    have lo := lower.resolve_left (fun eq => upper (.inl eq))
    have hi : ¬2 ≤ v.ord (form s) := fun h => upper (.inr h)
    omega
  · intro t ht eq
    exact good (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ s, ht, eq⟩⟩))

end AlgebraicCurves.Places.Proofs.Place_exists_uniformizing_separating_form
