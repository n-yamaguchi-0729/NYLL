/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FunctionFields.Extensions.ProjectiveProducts
public import Mathlib.FieldTheory.AlgebraicClosure

/-! # Recovering factors from scalar powers of conjugate products -/

public section

universe u

open IntermediateField

namespace AlgebraicCurve

variable {K : Type u} {E ι : Type*} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]

private theorem mem_scalars {x : E} (h : IsAlgebraic K x) :
    x ∈ Set.range (algebraMap K E) := by
  have hx : x ∈ algebraicClosure K E := mem_algebraicClosure_iff.mpr h
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K E)] at hx
  exact IntermediateField.mem_bot.mp hx

/-- If the conjugate of each shifted product coincides with it after
taking some nonzero power, each individual conjugate is among the
given factors. The power may depend arbitrarily on the shift. -/
theorem exists_eq_of_fixed_product_powers (s : Finset ι) (z : ι → E) {i : ι} (hi : i ∈ s)
    (σ : E ≃ₐ[K] E)
    (h : ∀ c : K, ∃ d : ℕ, d ≠ 0 ∧ σ ((∏ i ∈ s, (algebraMap K E c - z i)) ^ d) =
      (∏ i ∈ s, (algebraMap K E c - z i)) ^ d) :
    ∃ j ∈ s, σ (z i) = z j := by
  obtain ⟨t, ht⟩ := Infinite.exists_subset_card_eq K (2 * s.card + 1)
  have hcard : 2 * s.card < t.card := by rw [ht]; exact Nat.lt_succ_self _
  have hr (c : K) (_ : c ∈ t) : σ (∏ i ∈ s, (algebraMap K E c - z i)) /
      (∏ i ∈ s, (algebraMap K E c - z i)) ∈ Set.range (algebraMap K E) := by
    let x := ∏ i ∈ s, (algebraMap K E c - z i)
    change σ x / x ∈ Set.range (algebraMap K E)
    apply mem_scalars
    by_cases hx : x = 0
    · rw [hx, div_zero]
      exact isAlgebraic_zero
    obtain ⟨d, hd, he⟩ := h c
    change σ (x ^ d) = x ^ d at he
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero hd)
    rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hx)]
    exact isAlgebraic_one
  exact exists_eq_of_projective_products s z σ t hcard hr hi

end AlgebraicCurve
