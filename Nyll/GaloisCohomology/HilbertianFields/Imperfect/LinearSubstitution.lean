/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.Frobenius
public import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Linear substitution and Frobenius powers

Write `X` and `U` for two disjoint tuples of indeterminates. If
`P(X + bU)` has coefficients in a subfield omitting `b`, its derivatives
in the `X` variables vanish. Indeed each derivative in the `U` variables
is `b` times the corresponding derivative in the `X` variables, and both
have coefficients in the subfield. Setting `U = 0` then gives the same
vanishing for `P`.
-/

@[expose] public section

namespace HilbertianFields.Imperfect

open MvPolynomial

variable {K ι : Type*} [Field K]

/-- Substitute the tuple `X + bU` into a polynomial. -/
noncomputable def linearSubstitution (b : K) :
    MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ ι) K :=
  aeval fun i ↦ X (Sum.inl i) + C b * X (Sum.inr i)

/-- The two partial derivatives paired by a linear substitution agree
up to the scalar defining the substitution. -/
theorem pderiv_linearSubstitution (b : K) (P : MvPolynomial ι K) (i : ι) :
    pderiv (Sum.inr i) (linearSubstitution b P) =
      C b * pderiv (Sum.inl i) (linearSubstitution b P) := by
  classical
  have hX (j : ι) :
      pderiv (Sum.inr i) (linearSubstitution b (X j)) =
        C b * pderiv (Sum.inl i) (linearSubstitution b (X j)) := by
    simp only [linearSubstitution, aeval_X, map_add, pderiv_C_mul, pderiv_X,
      Pi.single_apply, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
      mul_zero, add_zero, zero_add]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [linearSubstitution, aeval_C, algebraMap_eq, pderiv_C, pderiv_C, mul_zero]
  | add P Q hp hq => rw [map_add, map_add, map_add, hp, hq, mul_add]
  | mul_X P j hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, hp, hX, mul_add, mul_assoc,
      mul_left_comm (linearSubstitution b P)]

private noncomputable def atZero :
    MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial ι K :=
  aeval (Sum.elim X (C ∘ fun _ ↦ (0 : K)))

private theorem atZero_linearSubstitution (b : K) (P : MvPolynomial ι K) :
    atZero (linearSubstitution b P) = P := by
  have h : atZero.comp (linearSubstitution b) =
      AlgHom.id K (MvPolynomial ι K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [atZero, linearSubstitution, AlgHom.comp_apply, aeval_X, map_add, map_mul,
      Sum.elim_inl, Sum.elim_inr, Function.comp_apply, map_zero, mul_zero, add_zero,
      AlgHom.id_apply]
  exact DFunLike.congr_fun h P

variable {F : Type*} [Field F] [Algebra F K]

private theorem atZero_map (P : MvPolynomial (ι ⊕ ι) F) :
    atZero (map (algebraMap F K) P) = map (algebraMap F K) (atZero P) := by
  rw [atZero, atZero, map_aeval_eq_aeval_map_map]
  congr 2
  funext j
  cases j with
  | inl i => exact (map_X _ _).symm
  | inr i =>
    simp only [Sum.elim_inr, Function.comp_apply, map_zero]

/-- A linear substitution with slope outside the subfield can have
coefficients in that subfield only when the original coefficients
descend and all partial derivatives vanish. -/
theorem descend_linearSubstitution {b : K} (hb : b ∉ Set.range (algebraMap F K))
    {P : MvPolynomial ι K} {Q : MvPolynomial (ι ⊕ ι) F}
    (hP : linearSubstitution b P = map (algebraMap F K) Q) :
    (∃ R : MvPolynomial ι F, P = map (algebraMap F K) R) ∧
      ∀ i, pderiv i P = 0 := by
  refine ⟨⟨atZero Q, ?_⟩, fun i ↦ ?_⟩
  · rw [← atZero_map, ← hP, atZero_linearSubstitution]
  have h := pderiv_linearSubstitution b P i
  rw [hP, pderiv_map, pderiv_map] at h
  have hz : pderiv (Sum.inl i) (linearSubstitution b P) = 0 := by
    rw [hP, pderiv_map]
    apply MvPolynomial.ext
    intro m
    have he := congrArg (fun R : MvPolynomial (ι ⊕ ι) K ↦ R.coeff m) h
    rw [coeff_map, coeff_C_mul, coeff_map] at he
    rw [coeff_map]
    by_contra hn
    apply hb
    refine ⟨(pderiv (Sum.inr i) Q).coeff m / (pderiv (Sum.inl i) Q).coeff m, ?_⟩
    rw [map_div₀, he, mul_div_cancel_right₀ _ hn]
  have h' := aeval_sumElim_pderiv_inl (linearSubstitution b P) (fun _ ↦ (0 : K)) i
  change atZero _ = pderiv i (atZero (linearSubstitution b P)) at h'
  rw [atZero_linearSubstitution, hz, map_zero] at h'
  exact h'.symm

end HilbertianFields.Imperfect
