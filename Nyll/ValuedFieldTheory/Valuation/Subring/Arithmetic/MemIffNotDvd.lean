/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.RingTheory.Noetherian.UniqueFactorizationDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Denominators away from the center of a valuation subring -/

@[expose] public section

namespace ValuationSubring

open IsLocalRing

/-- A fraction belongs to the valuation ring exactly when it can be written with a
denominator away from the principal prime defining the center. -/
theorem mem_iff_exists_not_dvd_of_prime_of_forall_mem_maximalIdeal_iff_dvd
    {K : Type*} [Field K] (S : Subring K) [IsNoetherianRing ↥S] (ϖ : ↥S) (hϖ : Prime ϖ)
    (O : ValuationSubring K) (hSO : ∀ s : ↥S, (s : K) ∈ O)
    (hcen : ∀ s : ↥S, (⟨(s : K), hSO s⟩ : ↥O) ∈ maximalIdeal ↥O ↔ ϖ ∣ s) :
    ∀ f : K, (∃ g h : ↥S, (h : K) ≠ 0 ∧ f * (h : K) = (g : K)) →
      (f ∈ O ↔ ∃ g h : ↥S, ¬ (ϖ ∣ h) ∧ f * (h : K) = (g : K)) := by
  intro f hf
  obtain ⟨g, h, hh, hfh⟩ := hf
  let π : O := ⟨(ϖ : K), hSO ϖ⟩
  have hπ : π ∈ maximalIdeal O := (hcen ϖ).mpr (dvd_refl ϖ)
  have hϖ0 : (ϖ : K) ≠ 0 := fun hz => hϖ.ne_zero (Subtype.ext hz)
  constructor
  · intro hfO
    have cancel (d : S) (n : ℕ) (z : S)
        (hz : f * ((ϖ : K) ^ n * (d : K)) = (z : K)) :
        ∃ z' : S, f * (d : K) = (z' : K) := by
      induction n generalizing z with
      | zero => exact ⟨z, by simpa only [pow_zero, one_mul] using hz⟩
      | succ n ih =>
        let c : O := ⟨f * (ϖ : K) ^ n * (d : K),
          O.mul_mem _ _ (O.mul_mem _ _ hfO (pow_mem (hSO ϖ) n)) (hSO d)⟩
        have hc : (z : K) = (c : K) * (ϖ : K) := by
          change (z : K) = f * (ϖ : K) ^ n * (d : K) * (ϖ : K)
          rw [← hz, pow_succ]
          ac_rfl
        have hzmem : (⟨(z : K), hSO z⟩ : O) ∈ maximalIdeal O := by
          have hzval : (⟨(z : K), hSO z⟩ : O) = c * π := Subtype.ext hc
          rw [hzval]
          exact (maximalIdeal O).mul_mem_left c hπ
        obtain ⟨z', hz'⟩ := (hcen z).mp hzmem
        have hzK : (z : K) = (ϖ : K) * (z' : K) := congrArg S.subtype hz'
        apply ih z'
        apply mul_left_cancel₀ hϖ0
        rw [← hzK, hc]
        change (ϖ : K) * (f * ((ϖ : K) ^ n * (d : K))) =
          f * (ϖ : K) ^ n * (d : K) * (ϖ : K)
        ac_rfl
    obtain ⟨n, d, hd, hh'⟩ := WfDvdMonoid.max_power_factor
      (fun hz : h = 0 => hh (congrArg S.subtype hz)) hϖ.irreducible
    have hhd : (h : K) = (ϖ : K) ^ n * (d : K) := by
      change S.subtype h = S.subtype ϖ ^ n * S.subtype d
      simpa only [map_mul, map_pow] using congrArg S.subtype hh'
    obtain ⟨z, hz⟩ := cancel d n g (by rwa [← hhd])
    exact ⟨z, d, hd, hz⟩
  · rintro ⟨z, d, hd, hfd⟩
    have hunit : IsUnit (⟨(d : K), hSO d⟩ : O) := by
      by_contra hnu
      exact hd ((hcen d).mp ((mem_maximalIdeal _).mpr hnu))
    have hd0 : (d : K) ≠ 0 := fun hz => hunit.ne_zero (Subtype.ext hz)
    have he : f = (z : K) * (d : K)⁻¹ := by
      rw [← hfd, mul_assoc, mul_inv_cancel₀ hd0, mul_one]
    rw [he]
    exact O.mul_mem _ _ (hSO z) (Submonoid.inv_mem_of_isUnit hunit)

end ValuationSubring
