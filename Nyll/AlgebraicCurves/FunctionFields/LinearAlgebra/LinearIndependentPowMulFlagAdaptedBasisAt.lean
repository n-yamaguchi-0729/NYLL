/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.MulMemLSpaceNsmulSuccReflects

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.EllNsmulEqCardFlagAdaptedBasisAt

/-! # Independence of the complete family adapted to a pole divisor

At the first two stable levels the flag basis formula determines the initial count
and the slope. For larger levels it suffices to compare the dimension of the
Riemann–Roch space with the dimension of the span containing it.
-/

public section

namespace AlgebraicCurve

open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_nsmul_eq_card_of_flagAdaptedBasisAt

theorem linearIndependent_pow_mul_of_flagAdaptedBasisAt_of_ell_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)))
    (M₀ d g₀ : ℕ)
    (hell : ∀ N, M₀ ≤ N → (ell (N • D) : ℤ) = N * d + 1 - g₀)
    {d' : ℕ} (y : Fin d' → F) (e : Fin d' → ℕ)
    (hle : ∀ σ, e σ ≤ M₀ + 1) (hy : ∀ σ, y σ ∈ LSpace ((e σ) • D))
    (hspan : ∀ M : ℕ, (LSpace (M • D) : Submodule K F)
      ≤ Submodule.span K {z | ∃ σ j, j + e σ ≤ M ∧ z = x ^ j * y σ})
    (hLIat : ∀ M ≤ M₀ + 1, LinearIndependent K
      (fun p : {p : Fin d' × ℕ // p.2 + e p.1 ≤ M} => x ^ p.val.2 * y p.val.1)) :
    LinearIndependent K (fun p : Fin d' × ℕ => x ^ p.2 * y p.1) := by
  let count (n : ℕ) := ∑ i ∈ Finset.univ.filter (fun i => e i ≤ n), (n + 1 - e i)
  have start (n : ℕ) (hn : n ≤ M₀ + 1) : ell (n • D) = count n := by
    have := hFD n
    exact ell_nsmul_eq_card_of_flagAdaptedBasisAt x D hD y e hy n (hspan n) (hLIat n hn)
  have growth (t : ℕ) : count (M₀ + t) = count M₀ + d' * t := by
    have term (i : Fin d') :
        (if e i ≤ M₀ + t then M₀ + t + 1 - e i else 0) =
        (if e i ≤ M₀ then M₀ + 1 - e i else 0) + t := by
      have := hle i
      split_ifs <;> omega
    unfold count
    simp only [Finset.sum_filter, term, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have dimension (t : ℕ) : ell ((M₀ + t) • D) = ell (M₀ • D) + d * t := by
    have step := hell (M₀ + t) (Nat.le_add_right _ _)
    rw [Nat.cast_add, add_mul, mul_comm (t : ℤ)] at step
    have initial := hell M₀ le_rfl
    have eq : (ell ((M₀ + t) • D) : ℤ) = (ell (M₀ • D) : ℤ) + d * (t : ℤ) := by omega
    exact_mod_cast eq
  have slope : d = d' := by
    have eq := dimension 1
    rw [start _ le_rfl, start M₀ (Nat.le_succ _), growth, mul_one, mul_one] at eq
    exact (Nat.add_left_cancel eq).symm
  rw [linearIndependent_iff_linearIndepOn_finset]
  intro s
  let weight (p : Fin d' × ℕ) := p.2 + e p.1
  let n := M₀ + s.sup weight
  let I := {p : Fin d' × ℕ // p.2 + e p.1 ≤ n}
  let : Fintype I := PDAux2Fae.fintypeIdx e n
  let b (p : I) := x ^ p.val.2 * y p.val.1
  have bound : Fintype.card I = ell (n • D) := by
    calc
      Fintype.card I = count n := PDAux2Fae.card_idx e n
      _ = ell (n • D) := by
        unfold n
        rw [growth, dimension, start M₀ (Nat.le_succ _), slope]
  have contains : LSpace (n • D) ≤ Submodule.span K (Set.range b) := by
    apply (hspan n).trans (Submodule.span_mono ?_)
    rintro _ ⟨i, j, h, rfl⟩
    exact ⟨⟨(i, j), h⟩, rfl⟩
  have finite : FiniteDimensional K (Submodule.span K (Set.range b)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range b)
  have hb : LinearIndependent K b :=
    linearIndependent_iff_card_le_finrank_span.mpr
      (bound.le.trans (Submodule.finrank_mono contains))
  let includeIndex (q : s) : I :=
    ⟨q.val, (Finset.le_sup (f := weight) q.property).trans (Nat.le_add_left _ _)⟩
  exact hb.comp includeIndex (fun _ _ eq => by
    have h := congrArg Subtype.val eq
    exact Subtype.ext h)

end AlgebraicCurve
