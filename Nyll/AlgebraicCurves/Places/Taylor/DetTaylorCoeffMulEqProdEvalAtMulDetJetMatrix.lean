/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Taylor.Taylor
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Taylor.IsConfluentPatternEqLtJetMult

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Multiplying a system of jets by a function

A nonzero permutation term in the determinant of the multiplication
operator preserves each place and can only increase orders. Its total
order is fixed, so every row is fixed.
-/

public section

namespace AlgebraicCurves.Places.Proofs.Det_taylorCoeff_mul_eq_prod_evalAt_mul_det_jetMatrix

open AlgebraicCurve AlgebraicCurve.Place

private theorem det_by_weight {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (A : Matrix I I K) (e : I → ℕ)
    (step : ∀ i j, A i j ≠ 0 → j = i ∨ e j < e i) :
    A.det = ∏ i, A i i := by
  classical
  rw [Matrix.det_apply, Finset.sum_eq_single_of_mem (1 : Equiv.Perm I) (Finset.mem_univ _)]
  · simp only [map_one, one_smul, Equiv.Perm.one_apply]
  intro σ _ ne
  suffices zero : ∏ i, A (σ i) i = 0 by rw [zero, smul_zero]
  by_contra nz
  have support (i : I) := step (σ i) i ((Finset.prod_ne_zero_iff.mp nz) i (Finset.mem_univ _))
  have le : ∀ i ∈ Finset.univ, e i ≤ e (σ i) :=
    fun i _ => (support i).elim (fun h => le_of_eq (congrArg e h)) le_of_lt
  have same := (Finset.sum_eq_sum_iff_of_le le).mp (Equiv.sum_comp σ e).symm
  apply ne
  exact Equiv.ext fun i => ((support i).resolve_right (not_lt.mpr
    (same i (Finset.mem_univ i)).ge)).symm

theorem _root_.AlgebraicCurve.det_taylorCoeff_mul_eq_prod_evalAt_mul_det_jetMatrix
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    {M : ℕ} (P : Fin M → Place K F) (t : Fin M → F) (e : Fin M → ℕ)
    (hpat : IsConfluentPattern P t e) (hrat : ∀ i, (P i).IsRational) (hord : ∀ i, (P i).ord (t i) =
      1)
    (u : Fin M → F) (hu : ∀ i j, u j ∈ (P i).toValuationSubring)
    (c : Place K F → F) (hc : ∀ i, c (P i) ∈ (P i).toValuationSubring) :
    (Matrix.of fun i j => (P i).taylorCoeff (t i) (e i) (u j * c (P i))).det
      = (∏ i, (P i).evalAt (c (P i))) * (jetMatrix P t e u).det := by
  classical
  let indices (i : Fin M) := Finset.univ.filter fun k => P k = P i ∧ e k ≤ e i
  let A : Matrix (Fin M) (Fin M) K := Matrix.of fun i k =>
    if k ∈ indices i then (P i).taylorCoeff (t i) (e i - e k) (c (P i)) else 0
  have det : A.det = ∏ i, (P i).evalAt (c (P i)) := by
    rw [det_by_weight A e]
    · refine Finset.prod_congr rfl fun i _ => ?_
      have mem : i ∈ indices i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, le_rfl⟩
      simp only [A, Matrix.of_apply, ite_eq_left mem, Nat.sub_self, taylorCoeff_zero]
    · intro i k nz
      have mem : k ∈ indices i := by
        by_contra h
        apply nz
        simp only [A, Matrix.of_apply, ite_eq_right h]
      obtain ⟨place, order⟩ := (Finset.mem_filter.mp mem).2
      exact order.eq_or_lt.imp (hpat.2.1 k i place) id
  have action : (Matrix.of fun i j => (P i).taylorCoeff (t i) (e i) (u j * c (P i))) =
      A * jetMatrix P t e u := by
    ext i j
    have range : (indices i).image e = Finset.range (e i + 1) := by
      ext q
      rw [Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2.2
      · intro le
        obtain ⟨k, place, eq⟩ := hpat.exists_eq_of_lt_jetMult i (le.trans_lt (hpat.2.2 i))
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, place, eq.trans_le le⟩, eq⟩
    have inj : Set.InjOn e (indices i) := by
      intro a ha b hb
      exact hpat.2.1 a b ((Finset.mem_filter.mp ha).2.1.trans (Finset.mem_filter.mp hb).2.1.symm)
    rw [Matrix.of_apply, taylorCoeff_mul _ (hrat i) (hord i) (hu i j) (hc i),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← range, Finset.sum_image inj,
      Matrix.mul_apply]
    simp only [A, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_mem,
      Finset.univ_inter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have place := (Finset.mem_filter.mp hk).2.1
    rw [jetMatrix_apply, hpat.1 k i place, place, mul_comm]
  rw [action, Matrix.det_mul, det]

end AlgebraicCurves.Places.Proofs.Det_taylorCoeff_mul_eq_prod_evalAt_mul_det_jetMatrix
