/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Idempotents
public import Nyll.JannsenWingberg.Cohomology.TwistedGroupAlgebra

/-! # Gluing the hyperbolic projection across inertia factors -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

variable {R G I : Type*} [CommRing R] [Group G] [Fintype I] [LinearOrder I]

/-- Local idempotents on the fixed inertia factors glue to a single projection.
On each pair exchanged by the involution the entire earlier factor is chosen.
This works in the original group algebra, so the resulting projection is
equivariant for the regular action. -/
theorem exists_twistedCupProjector_of_centralInertiaFactors
    (η : G →* Rˣ) (d : R[G]) (j : I → R[G]) (hj : CompleteOrthogonalIdempotents j)
    (hC : ∀ i x, Commute (j i) x) (σ : Equiv.Perm I) (hσ : Function.Involutive σ)
    (hStar : ∀ i, twistedGroupAlgebraStar η (j i) = j (σ i))
    (hFixed : ∀ i, σ i = i → ∃ e : R[G],
      e * j i = e ∧ e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = j i * d) :
    ∃ e : R[G], e * e = e ∧ e * d + d * twistedGroupAlgebraStar η e = d := by
  classical
  let S := twistedGroupAlgebraStar η
  let c (i : I) : R[G] :=
    if h : σ i = i then Classical.choose (hFixed i h) else if i < σ i then j i else 0
  have hSpec (i : I) (h : σ i = i) :
      c i * j i = c i ∧ c i * c i = c i ∧ c i * d + d * S (c i) = j i * d := by
    simpa only [c, dite_eq_left h] using Classical.choose_spec (hFixed i h)
  have hLocal (i : I) : c i * j i = c i ∧ c i * c i = c i := by
    by_cases hi : σ i = i
    · exact ⟨(hSpec i hi).1, (hSpec i hi).2.1⟩
    by_cases hlt : i < σ i
    · simp only [c, dite_eq_right hi, ite_eq_left hlt, (hj.idem i).eq, and_self]
    · simp only [c, dite_eq_right hi, ite_eq_right hlt, zero_mul, and_self]
  have hCross (i k : I) (hik : i ≠ k) : c i * c k = 0 := by
    have he : j k * c k = c k := ((hC k (c k)).eq).trans (hLocal k).1
    calc
      c i * c k = (c i * j i) * (j k * c k) := by rw [(hLocal i).1, he]
      _ = 0 := by rw [mul_assoc (c i), ← mul_assoc (j i), hj.ortho hik, zero_mul, mul_zero]
  have hPair (i : I) : c i * d + d * S (c (σ i)) = j i * d := by
    by_cases hi : σ i = i
    · rw [hi]
      exact (hSpec i hi).2.2
    have hσi := hσ i
    have hn : σ (σ i) ≠ σ i := by rw [hσi]; exact Ne.symm hi
    by_cases hlt : i < σ i
    · have hNot : ¬ σ i < σ (σ i) := by rw [hσi]; exact not_lt_of_ge hlt.le
      simp only [c, dite_eq_right hi, ite_eq_left hlt, dite_eq_right hn, ite_eq_right hNot,
        map_zero, mul_zero, add_zero]
    · have hYes : σ i < i := lt_of_le_of_ne (le_of_not_gt hlt) hi
      have hc : c i = 0 := by simp only [c, dite_eq_right hi, ite_eq_right hlt]
      have hs : c (σ i) = j (σ i) := by
        simp only [c, dite_eq_right hn, hσi, ite_eq_left hYes]
      rw [hc, hs, zero_mul, zero_add]
      change d * twistedGroupAlgebraStar η (j (σ i)) = j i * d
      rw [hStar, hσi, (hC i d).eq]
  refine ⟨∑ i, c i, ?_, ?_⟩
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun k _ hn => hCross i k hn.symm)]
    · exact (hLocal i).2
    · exact fun h => (h (Finset.mem_univ i)).elim
  have hReindex : (∑ i, S (c i)) = ∑ i, S (c (σ i)) := by
    exact (Fintype.sum_equiv σ (fun i => S (c (σ i))) (fun i => S (c i)) (fun _ => rfl)).symm
  change (∑ i, c i) * d + d * S (∑ i, c i) = d
  rw [map_sum, hReindex, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [hPair, ← Finset.sum_mul, hj.complete, one_mul]

end JannsenWingberg
