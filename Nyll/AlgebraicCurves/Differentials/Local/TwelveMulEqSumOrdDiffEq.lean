/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic

/-! # Counting contributions to the canonical degree -/

public section

namespace AlgebraicCurve

/-- Sum the weighted defect of a fibre from its local equation. -/
private theorem sum_defect {ι : Type*} (S : Finset ι) (d e : ι → ℤ) (k : ℤ)
    (localEq : ∀ v ∈ S, 6 * d v = k * (e v - if e v = 1 then 1 else 0)) :
    6 * ∑ v ∈ S, d v = k * ((∑ v ∈ S, e v) - ((S.filter fun v => e v = 1).card : ℤ)) := by
  rw [Finset.mul_sum, Finset.sum_congr rfl localEq, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_boole]

theorem twelve_mul_eq_of_sum_ordDiff_eq {K F : Type*} [Field K] [Field F]
  [Algebra K F] (t : F) (S₀ S₁ Sinf : Finset (Place K F)) (ψ : ℕ) (g : ℤ) (h₀ : ∀ v ∈ S₀, v.ordDiff
  (KaehlerDifferential.D K F t) = v.ord t - 1 ∧ 0 < v.ord t ∧ v.ord t ∣ 3) (h₁ : ∀ v ∈ S₁,
  v.ordDiff (KaehlerDifferential.D K F t) = v.ord (t - algebraMap K F 1728) - 1 ∧ 0 < v.ord (t -
  algebraMap K F 1728) ∧ v.ord (t - algebraMap K F 1728) ∣ 2) (hinf : ∀ v ∈ Sinf, v.ordDiff
  (KaehlerDifferential.D K F t) = v.ord t - 1 ∧ v.ord t < 0) (hψ₀ : ∑ v ∈ S₀, v.ord t = ψ) (hψ₁ : ∑
  v ∈ S₁, v.ord (t - algebraMap K F 1728) = ψ) (hψinf : ∑ v ∈ Sinf, -v.ord t = ψ) (S : Finset
  (Place K F)) (hS : ∀ v, v ∈ S ↔ v ∈ S₀ ∨ v ∈ S₁ ∨ v ∈ Sinf) (hcan : ∑ v ∈ S, v.ordDiff
  (KaehlerDifferential.D K F t) = 2 * g - 2) : 12 * g = 12 + ψ - 3 * ((S₁.filter fun v => v.ord (t
  - algebraMap K F 1728) = 1).card : ℤ) - 4 * ((S₀.filter fun v => v.ord t = 1).card : ℤ) - 6 *
  (Sinf.card : ℤ) := by
  classical
  let d := fun v : Place K F => v.ordDiff (KaehlerDifferential.D K F t)
  have branch₀ (v : Place K F) (hv : v ∈ S₀) :
      d v = v.ord t - 1 ∧ (v.ord t = 1 ∨ v.ord t = 3) := by
    obtain ⟨hd, hp, hdiv⟩ := h₀ v hv
    refine ⟨hd, ?_⟩
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) hdiv
    by_cases h : v.ord t = 2
    · rw [h] at hdiv
      omega
    · omega
  have branch₁ (v : Place K F) (hv : v ∈ S₁) :
      d v = v.ord (t - algebraMap K F 1728) - 1 ∧
        v.ord (t - algebraMap K F 1728) ≤ 2 ∧ 0 < v.ord (t - algebraMap K F 1728) := by
    obtain ⟨hd, hp, hdiv⟩ := h₁ v hv
    exact ⟨hd, Int.le_of_dvd (by decide) hdiv, hp⟩
  have a := sum_defect S₀ d (fun v => v.ord t) 4 (by
    intro v hv
    have := branch₀ v hv
    split <;> omega)
  have b := sum_defect S₁ d (fun v => v.ord (t - algebraMap K F 1728)) 3 (by
    intro v hv
    have := branch₁ v hv
    split <;> omega)
  rw [hψ₀] at a
  rw [hψ₁] at b
  have c : (∑ v ∈ Sinf, d v) = -(ψ : ℤ) - Sinf.card := by
    rw [Finset.sum_congr rfl (fun v hv => (hinf v hv).1), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← hψinf, Finset.sum_neg_distrib, neg_neg]
  -- Only the support of d must be counted once. Shared points contribute zero.
  have cover (T : Finset (Place K F)) (sub : T ⊆ S) :
      (∑ v ∈ S, if v ∈ T then d v else 0) = ∑ v ∈ T, d v := by
    rw [← Finset.sum_filter, show S.filter (· ∈ T) = T by
      ext v
      rw [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨sub h, h⟩⟩]
  have total : (∑ v ∈ S, d v) = (∑ v ∈ S₀, d v) + (∑ v ∈ S₁, d v) + ∑ v ∈ Sinf, d v := by
    rw [← cover S₀ (fun v hv => (hS v).mpr (.inl hv)),
      ← cover S₁ (fun v hv => (hS v).mpr (.inr (.inl hv))),
      ← cover Sinf (fun v hv => (hS v).mpr (.inr (.inr hv))),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have h := (hS v).mp hv
    have hi : v ∈ Sinf → d v = v.ord t - 1 ∧ v.ord t < 0 := hinf v
    by_cases h0 : v ∈ S₀
    · have e := branch₀ v h0
      have outside : v ∉ Sinf := fun he => by have := hi he; omega
      simp only [h0, outside, ite_true, ite_false]
      by_cases h1 : v ∈ S₁
      · have := branch₁ v h1
        simp only [h1, ite_true]
        omega
      · simp only [h1, ite_false, add_zero]
    · simp only [h0, ite_false, zero_add]
      by_cases h1 : v ∈ S₁
      · have e := branch₁ v h1
        have outside : v ∉ Sinf := fun he => by have := hi he; omega
        simp only [h1, outside, ite_true, ite_false, add_zero]
      · simp only [h1, (h.resolve_left h0).resolve_left h1, ite_true, ite_false, zero_add]
  change (∑ v ∈ S, d v) = 2 * g - 2 at hcan
  omega

end AlgebraicCurve
