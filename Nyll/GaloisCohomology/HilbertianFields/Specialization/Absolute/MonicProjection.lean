/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.RationalDescent.Coordinates
public import Mathlib.Algebra.Polynomial.Monic

/-!
# Projection of monic equations to the constant field

A linear functional fixing one projects a monic equation onto a
monic equation over the base of the same degree. Its evaluation on
ground-field arguments is the projection of the original evaluation.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Project the coefficients of a monic equation without changing
the leading term. -/
theorem exists_monic_projection (φ : L →ₗ[K] K) (hφ : φ 1 = 1)
    {q : Polynomial (MvPolynomial ι L)} (hq : q.Monic) :
    ∃ p : Polynomial (MvPolynomial ι K), p.Monic ∧ p.natDegree = q.natDegree ∧
      ∀ (x : ι → K) (b : K), eval₂ (MvPolynomial.eval x) b p =
        φ (eval₂ (MvPolynomial.eval (algebraMap K L ∘ x)) (algebraMap K L b) q) := by
  choose a ha using fun i ↦ RationalDescent.exists_coordinate φ (q.coeff i)
  let r := ∑ i ∈ Finset.range q.natDegree, C (a i) * X ^ i
  have hdeg : r.degree < q.natDegree := by
    unfold r
    rw [← Fin.sum_univ_eq_sum_range]
    exact degree_sum_fin_lt (fun i ↦ a i)
  refine ⟨X ^ q.natDegree + r, monic_X_pow_add hdeg, ?_, fun x b ↦ ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdeg), natDegree_X_pow]
  · have hl (z : L) (n : ℕ) : φ (z * algebraMap K L b ^ n) = φ z * b ^ n := by
      rw [← map_pow, mul_comm z, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have hpow (n : ℕ) : φ (algebraMap K L b ^ n) = b ^ n := by
      simpa only [one_mul, hφ] using hl 1 n
    conv_rhs => rw [hq.as_sum]
    unfold r
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, map_add,
      map_sum, hpow, hl, ha]

end HilbertianFields
