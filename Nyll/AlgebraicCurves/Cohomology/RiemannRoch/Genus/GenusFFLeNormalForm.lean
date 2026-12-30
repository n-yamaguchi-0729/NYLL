/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Divisors.Degree.PoleDivisorTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.EllNsmulEqAlgClosed
public import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Genus bound from a weighted multiplication table

At each place minimize the order corrected by the prescribed pole weight.
Squaring a minimizing element and using the table shows the minimum cannot
be negative. A direct sum of polynomial spaces then injects into a large
Riemann–Roch space.
-/

public section

namespace AlgebraicCurve

universe u v

open Polynomial Module

private theorem polynomial_bound {L F : Type*} [Field L] [Field F] [Algebra L F]
    {D : Divisor L F} (effective : 0 ≤ D) {y : F} (mem : y ∈ LSpace D)
    {m : ℕ} {p : L[X]} (deg : p.natDegree ≤ m) : aeval y p ∈ LSpace (m • D) := by
  have power (j : ℕ) : y ^ j ∈ LSpace (j • D) := by
    induction j with
    | zero => rw [pow_zero, zero_smul]; exact one_mem_lSpace_zero
    | succ j ih => rw [pow_succ, succ_nsmul]; exact mul_mem_lSpace_add ih mem
  rw [aeval_eq_sum_range]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
  exact lSpace_mono (nsmul_le_nsmul_left effective
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans deg)) (power j)

theorem genusFF_le_of_normalForm
    {L : Type u} {F' : Type v} [Field L] [IsAlgClosed L] [Field F'] [Algebra L F']
    (n : ℕ) (y : F') (hy : Transcendental L y)
    (hfd : FiniteDimensional (IntermediateField.adjoin L ({y} : Set F')) F')
    (hdegF : Module.finrank (IntermediateField.adjoin L ({y} : Set F')) F' = n + 1)
    (s : Fin (n + 1) → F') (d : Fin (n + 1) → ℕ) (hs0 : s 0 = 1) (hd0 : d 0 = 0)
    (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (c : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → L[X])
    (hmul : ∀ i j, s i * s j = ∑ k, Polynomial.aeval y (c i j k) * s k)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → (c i j k).natDegree ≤ d i + d j - d k)
    (hind : ∀ e : Fin (n + 1) → L[X], ∑ i, Polynomial.aeval y (e i) * s i = 0 → e = 0) :
    genusFF L F' + n ≤ ∑ i, d i := by
  classical
  have : FiniteDimensional (IntermediateField.adjoin L ({y} : Set F')) F' := hfd
  obtain ⟨D, pole⟩ := exists_poleDivisor_of_transcendental y hy
  have effective : 0 ≤ D := fun w => (pole w).symm ▸ le_max_left _ _
  have regular : y ∈ LSpace D := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun w => ?_)
    rw [pole]
    omega
  have small (i) : d i ≤ 2 := by
    by_cases e : i = 0
    · rw [e, hd0]; exact Nat.zero_le _
    · have := hd i e
      omega
  have sectionBound (j) : s j ∈ LSpace (d j • D) := by
    refine mem_lSpace_iff_ord.mpr (Or.inr fun w => ?_)
    let weight (i) := w.ord (s i) + (d i : ℤ) * D w
    obtain ⟨i, _, minimal⟩ := Finset.exists_min_image Finset.univ weight Finset.univ_nonempty
    suffices nonneg : 0 ≤ weight i by
      have h := nonneg.trans (minimal j (Finset.mem_univ _))
      rw [smul_apply, nsmul_eq_mul]
      unfold weight at h
      omega
    by_cases zeroth : i = 0
    · simp only [weight, zeroth, hs0, w.ord_one, hd0, Nat.cast_zero, zero_mul, zero_add,
        le_refl]
    by_cases zero : s i = 0
    · unfold weight
      rw [zero, w.ord_zero, zero_add]
      exact mul_nonneg (Int.natCast_nonneg _) (effective w)
    let bound := weight i - ((d i : ℤ) + d i) * D w
    have square : s i * s i = 0 ∨ bound ≤ w.ord (s i * s i) := by
      rw [hmul]
      apply w.eq_zero_or_le_ord_sum
      intro k _
      rcases eq_or_ne (aeval y (c i i k)) 0 with hc | hc
      · exact Or.inl (by rw [hc, zero_mul])
      rcases eq_or_ne (s k) 0 with hk | hk
      · exact Or.inl (by rw [hk, mul_zero])
      right
      rw [w.ord_mul hc hk]
      have low := (mem_lSpace_iff_ord.mp
        (polynomial_bound effective regular (hdeg i i k zeroth zeroth))).resolve_left hc w
      have le : d k ≤ d i + d i := by
        have := hd i zeroth
        have := small k
        omega
      rw [smul_apply, nsmul_eq_mul, Nat.cast_sub le, Nat.cast_add] at low
      have best := minimal k (Finset.mem_univ _)
      dsimp only [bound, weight] at best ⊢
      nlinarith only [low, best]
    have cmp := square.resolve_left (mul_ne_zero zero zero)
    rw [w.ord_mul zero zero] at cmp
    dsimp only [bound, weight] at cmp ⊢
    nlinarith only [cmp]
  obtain ⟨base, M, _, formula⟩ := exists_ell_nsmul_eq_of_isAlgClosed_of_transcendental y hy D pole
  let N := M + 2
  have large (i) : d i ≤ N := (small i).trans (Nat.le_add_left _ _)
  let P (i : Fin (n + 1)) := ↥(degreeLT L (N - d i + 1))
  let combine : (∀ i, P i) →ₗ[L] F' :=
    { toFun := fun p => ∑ i, aeval y (p i).val * s i
      map_add' := by
        intro p q
        unfold P at p q
        simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro r p
        unfold P at p
        simp only [Pi.smul_apply, SetLike.val_smul, map_smul, smul_mul_assoc, Finset.smul_sum,
          RingHom.id_apply] }
  have rangeBound (p) : combine p ∈ LSpace (N • D) := by
    change (∑ i, aeval y (p i).val * s i) ∈ _
    refine Submodule.sum_mem _ fun i _ => ?_
    have deg : (p i).val.natDegree ≤ N - d i := by
      rcases eq_or_ne (p i).val 0 with e | e
      · rw [e, natDegree_zero]; exact Nat.zero_le _
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt e).mpr (mem_degreeLT.mp (p i).property))
    have h := mul_mem_lSpace_add (polynomial_bound effective regular deg) (sectionBound i)
    rwa [← add_smul, Nat.sub_add_cancel (large i)] at h
  let into := combine.codRestrict _ rangeBound
  have injective : Function.Injective into := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun p h => ?_)
    have relation := hind (fun i => (p i).val) (congrArg Subtype.val h)
    exact funext fun i => Subtype.ext (congrFun relation i)
  have : IsCurveOver L F' := isCurveOver_of_transcendental_of_perfectField hy hfd
  have : FiniteDimensional L (LSpace (0 : Divisor L F')) :=
    Module.finite_of_finrank_pos (show 0 < ell (0 : Divisor L F') by omega)
  have := finiteDimensional_lSpace (N • D)
  have rank (i) : finrank L (P i) = N - d i + 1 := by
    unfold P
    rw [LinearEquiv.finrank_eq (degreeLTEquiv L _), Module.finrank_fin_fun]
  have : ∀ i, FiniteDimensional L (P i) := fun i =>
    (degreeLTEquiv L (N - d i + 1)).symm.finiteDimensional
  have lower : (∑ i, (N - d i + 1)) ≤ ell (N • D) := by
    have h := LinearMap.finrank_le_finrank_of_injective injective
    rw [Module.finrank_pi_fintype] at h
    simpa only [rank] using h
  have count : (∑ i, (N - d i + 1)) + ∑ i, d i = (n + 1) * (N + 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin (n + 1), (N + 1) := Finset.sum_congr rfl fun i _ => by
        have := large i
        omega
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have size := formula N (Nat.le_add_right _ _)
  rw [degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental y hy D pole,
    hdegF] at size
  have total := congrArg (fun x : ℕ => (x : ℤ)) count
  push_cast at total size
  have result : (genusFF L F' : ℤ) + n ≤ ∑ i, (d i : ℤ) := by
    have low := Int.ofNat_le.mpr lower
    push_cast at low
    nlinarith only [low, total, size]
  exact_mod_cast result

end AlgebraicCurve
