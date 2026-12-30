/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus

import Nyll.AlgebraicCurves.Geometry.OneLeDeg

/-!
Vanishing of the index of specialty for sufficiently large multiples of a place divisor.
-/

@[expose] public section

open AlgebraicCurve

theorem AlgebraicCurve.exists_indexOfSpecialty_nsmul_single_eq_zero_of_genusReached
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (Q : Place K F) :
    ∃ n : ℕ, indexOfSpecialty ((n : ℤ) • Finsupp.single Q (1 : ℤ)) = 0 := by
  classical
  let b := (indexOfSpecialty (0 : Divisor K F) : ℤ) + γ
  let n := b.toNat
  let D : Divisor K F := (n : ℤ) • Finsupp.single Q 1
  have hdegree : b ≤ Divisor.degree D := by
    change b ≤ Divisor.degree ((n : ℤ) • Finsupp.single Q 1)
    rw [map_zsmul, Divisor.degree_single, one_mul, smul_eq_mul]
    have hdegQ : (1 : ℤ) ≤ (Q.deg : ℤ) := by exact_mod_cast one_le_deg Q
    exact (Int.self_le_toNat b).trans (le_mul_of_one_le_right (Int.natCast_nonneg n) hdegQ)
  refine ⟨n, ?_⟩
  change indexOfSpecialty D = 0
  by_contra hvanish
  have hnontrivial : Nontrivial (omegaSpace D) := by
    apply Module.nontrivial_of_finrank_pos (R := K)
    rw [finrank_omegaSpace_eq_indexOfSpecialty]
    exact Nat.pos_of_ne_zero hvanish
  obtain ⟨μ, hμ⟩ := exists_ne (0 : omegaSpace D)
  have hμ0 : (μ : Module.Dual K (adeleSpace K F)) ≠ 0 :=
    fun he => hμ (Subtype.ext he)
  have : Module.Finite K (omegaSpace (0 : Divisor K F)) := omegaSpace_finite_of_genusReached h 0
  have hbound := ell_sub_le_indexOfSpecialty D (0 : Divisor K F) μ.property hμ0
  rw [sub_zero] at hbound
  have hmax := h.isMax D
  omega
