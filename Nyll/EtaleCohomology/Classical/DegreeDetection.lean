/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.AdicKummerBoundary
import Nyll.EtaleCohomology.Classical.KummerH2Kernel
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Detection of a rational first Chern class by integral degree

A class killed by the rational Kummer map has a fixed ℓ-power multiple
divisible by every ℓ-power in H¹ of the multiplicative group. Consequently
every integral degree of the class is zero. No vanishing of the Brauer
group is required.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory EtaleCohomology.Classical
open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology

attribute [local instance] EtaleFundamentalGroups.Cohomology.smallEtaleHasExt

private theorem exists_pow_nsmul_eq_zero_of_tmul_eq_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {A : Type*} [AddCommGroup A] [Module ℤ_[ℓ] A] (x : A)
    (hx : (1 : ℚ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] x = 0) : ∃ n : ℕ, ℓ ^ n • x = 0 := by
  obtain ⟨a, ha, h⟩ := (IsLocalizedModule.mem_ker_iff ℤ_[ℓ]⁰
    (g := TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] A 1) (m := x)).mp hx
  have hn : a ≠ 0 := nonZeroDivisors.ne_zero ha
  refine ⟨a.valuation, ?_⟩
  have he : ((PadicInt.unitCoeff hn : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ a.valuation) • x = 0 :=
    (congrArg (· • x) (PadicInt.unitCoeff_spec hn).symm).trans h
  rw [mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at he
  exact (Submodule.smul_mem_iff_of_isUnit (⊥ : Submodule ℤ_[ℓ] A)
    (PadicInt.unitCoeff hn).isUnit).mp he

private theorem eq_zero_of_dvd_all_powers {ℓ : ℕ} [Fact ℓ.Prime] (z : ℤ)
    (hz : ∀ r : ℕ, (ℓ ^ (r + 1) : ℤ) ∣ z) : z = 0 := by
  by_contra h
  have hpos := Int.natAbs_pos.mpr h
  obtain ⟨m, hm⟩ := hz z.natAbs
  have hd : ℓ ^ (z.natAbs + 1) ∣ z.natAbs := by
    refine ⟨m.natAbs, ?_⟩
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hm
  have ht : z.natAbs + 1 < ℓ ^ (z.natAbs + 1) :=
    (Nat.lt_two_pow_self).trans_le
      (Nat.pow_le_pow_left (Fact.out : ℓ.Prime).two_le _)
  exact (Nat.not_lt_of_le (Nat.le_of_dvd hpos hd)) (Nat.lt_of_succ_lt ht)

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))

/-- A nonzero integer degree detects the rational Kummer class. -/
theorem rationalKummerBoundary_ne_zero_of_degree
    (d : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1 →+ ℤ)
    (a : Sheaf.H.{u} (etaleMultiplicativeGroupSheaf X) 1) (ha : d a ≠ 0) :
    rationalKummerBoundary c ℓ hℓ a ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := exists_pow_nsmul_eq_zero_of_tmul_eq_zero
    (integralKummerBoundary c ℓ hℓ a) h
  let b := ℓ ^ n • a
  have hb : integralKummerBoundary c ℓ hℓ b = 0 := (map_nsmul _ _ _).trans hn
  have hd : d b = 0 := by
    apply eq_zero_of_dvd_all_powers (ℓ := ℓ)
    intro r
    have hf : finiteKummerBoundary c ℓ hℓ r b = 0 :=
      (congrArg (ellAdicProjection X ℓ 2 r) hb).trans (map_zero _)
    have hk := (finiteKummerBoundary_kummer c ℓ hℓ r b).symm.trans
      ((congrArg (finiteLevelKummerCohomologyEquiv c ℓ hℓ r 2) hf).trans (map_zero _))
    obtain ⟨z, hz⟩ := (kummerBoundary_one_eq_zero_iff X
      (pow_pos (Fact.out : ℓ.Prime).pos (r + 1))
      (etaleKummerExponentUnit_of_base c
        (by simpa only [Nat.cast_pow] using hℓ.pow (r + 1))) b).mp hk
    refine ⟨d z, ?_⟩
    rw [← hz, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  dsimp only [b] at hd
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow] at hd
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)) ha hd

end EtaleCohomology
