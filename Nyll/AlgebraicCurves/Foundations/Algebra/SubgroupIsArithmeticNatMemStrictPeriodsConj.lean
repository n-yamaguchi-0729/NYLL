/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.ModularForms.Cusps
import Mathlib.GroupTheory.Index

/-! # Uniform integer periods via the finite coset space -/

@[expose] public section

open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup ConjAct
open scoped MatrixGroups Pointwise

theorem Subgroup.IsArithmetic.exists_nat_mem_strictPeriods_conj (𝒢 : Subgroup (GL (Fin 2)
  ℝ)) [𝒢.IsArithmetic] : ∃ M : ℕ, 0 < M ∧ ∀ γ : SL(2, ℤ), (M : ℝ) ∈ (ConjAct.toConjAct
  (Matrix.SpecialLinearGroup.mapGL ℝ γ) • 𝒢).strictPeriods := by
  let H := 𝒢.comap (mapGL (R := ℤ) ℝ)
  have : H.FiniteIndex := Subgroup.IsArithmetic.finiteIndex_comap 𝒢
  let m := H.index.factorial
  have uniform (x : SL(2, ℤ)) : mapGL ℝ (x ^ m) ∈ 𝒢 :=
    Subgroup.pow_mem_of_index_ne_zero_of_dvd (H := H) Subgroup.FiniteIndex.index_ne_zero x
      (fun _ pos le => Nat.dvd_factorial pos le)
  have period : (1 : ℝ) ∈ (mapGL (R := ℤ) ℝ).range.strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩
  obtain ⟨x, hx⟩ := Subgroup.mem_strictPeriods_iff.mp period
  have translate : mapGL ℝ (x ^ m) = upperRightHom (m : ℝ) := by
    rw [map_pow, hx, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine ⟨m, Nat.factorial_pos _, fun γ => ?_⟩
  have hit := uniform (MulAut.conj γ⁻¹ x)
  rw [← map_pow, MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv, translate] at hit
  rw [Subgroup.mem_strictPeriods_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ← toConjAct_inv, toConjAct_smul, inv_inv]
  exact hit
