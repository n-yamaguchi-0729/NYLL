/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.RingTheory.Valuation.RankOne

import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.UnitApplyEqMul

/-!
# Closed subspaces over closed subfields

Pass to the surjective valuation before applying power cofinality. The induced
norm on the subfield then supplies the complete scalar field for the usual
closed-subspace theorem.
-/

@[expose] public section

theorem Valuation.rankOne_of_small_powers {L Γ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ) [v.IsNontrivial]
    (h : ∀ x y : L, v x < 1 → y ≠ 0 → ∃ n : ℕ, v x ^ n ≤ v y) :
    Nonempty v.RankOne := by
  apply Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
  apply v.restrict.mulArchimedean_of_small_powers
  · exact MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (v : L →*₀ Γ)
  · intro x y hx hy
    obtain ⟨n, hn⟩ := h x y (v.restrict_lt_one_iff.mp hx) hy
    exact ⟨n, v.restrict_le_iff.mpr (by rwa [map_pow])⟩

theorem Valued.isClosed_submodule_of_finiteDimensional_of_isClosed_subfield
    (K : Type*) [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [hv : Valued K Γ₀]
      [CompleteSpace K]
    (hrk : ∀ x y : K, Valued.v x < 1 → y ≠ 0 → ∃ n : ℕ, Valued.v x ^ n ≤ Valued.v y)
    (K₀' : Subfield K) (hcl : IsClosed (K₀' : Set K)) (hnt : ∃ x ∈ K₀', x ≠ 0 ∧ Valued.v x < 1)
    (V : Submodule ↥K₀' K) [FiniteDimensional ↥K₀' ↥V] :
    IsClosed (V : Set K) := by
  obtain ⟨z, hz, hne, hsmall⟩ := hnt
  have : hv.v.IsNontrivial := ⟨⟨z, hv.v.ne_zero_iff.mpr hne, hsmall.ne⟩⟩
  let : hv.v.RankOne := (hv.v.rankOne_of_small_powers hrk).some
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K Γ₀
  have hzNorm : ‖z‖ < 1 := Valued.toNormedField.norm_lt_one_iff.mpr hsmall
  let : NontriviallyNormedField K₀' :=
    NontriviallyNormedField.ofNormNeOne
      ⟨⟨z, hz⟩, fun he ↦ hne (congrArg Subtype.val he), hzNorm.ne⟩
  have : CompleteSpace K₀' := hcl.completeSpace_coe
  have : ContinuousSMul K₀' K :=
    ⟨(continuous_subtypeVal.comp continuous_fst).mul continuous_snd⟩
  exact V.isClosed_of_finiteDimensional
