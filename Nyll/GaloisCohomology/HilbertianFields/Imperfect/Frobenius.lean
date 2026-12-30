/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Recognizing Frobenius powers of multivariate polynomials

In prime characteristic, vanishing of the partial derivatives forces
divisibility of all exponents by the characteristic. If the coefficients
also admit Frobenius roots, the polynomial itself does.
-/

@[expose] public section

namespace HilbertianFields.Imperfect

open MvPolynomial

variable {K ι : Type*} [Field K] (p : ℕ) [CharP K p]

/-- Each exponent of a variable in the support is divisible by the
characteristic if the corresponding partial derivative vanishes. -/
theorem dvd_exponent_of_pderiv_eq_zero {P : MvPolynomial ι K} {i : ι}
    (h : pderiv i P = 0) {m : ι →₀ ℕ} (hm : m ∈ P.support) : p ∣ m i := by
  by_cases hi : m i = 0
  · rw [hi]
    exact dvd_zero p
  let d := m - Finsupp.single i 1
  have hd : d + Finsupp.single i 1 = m := Finsupp.sub_add_single_one_cancel hi
  have he : d i + 1 = m i := by
    simpa only [add_apply, Finsupp.single_eq_same] using
      congrArg (fun v : ι →₀ ℕ ↦ v i) hd
  have hz := coeff_pderiv (i := i) P d
  rw [h, hd, ← Nat.cast_add_one, he] at hz
  exact (CharP.cast_eq_zero_iff K p _).mp
    ((mul_eq_zero.mp hz.symm).resolve_left (mem_support_iff.mp hm))

/-- A polynomial with Frobenius power coefficients and zero partial
derivatives is a Frobenius power over the same field. -/
theorem exists_pow_of_pderiv_eq_zero [Fact p.Prime] {P : MvPolynomial ι K}
    (hc : ∀ m, ∃ a : K, a ^ p = P.coeff m)
    (hd : ∀ i, pderiv i P = 0) :
    ∃ Q : MvPolynomial ι K, Q ^ p = P := by
  change P ∈ (frobenius (MvPolynomial ι K) p).range
  rw [P.as_sum]
  apply Subring.sum_mem
  intro m hm
  obtain ⟨a, ha⟩ := hc m
  let d := m.mapRange (· / p) (Nat.zero_div p)
  have he : p • d = m := by
    apply Finsupp.ext
    intro i
    rw [smul_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (dvd_exponent_of_pderiv_eq_zero p (hd i) hm)
  refine ⟨monomial d a, ?_⟩
  change monomial d a ^ p = _
  rw [monomial_pow, he, ha]

end HilbertianFields.Imperfect
