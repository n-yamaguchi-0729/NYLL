/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Hilbertian
public import Nyll.GaloisCohomology.HilbertianFields.PolynomialRing.DegreeAbsoluteValue
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Polynomial specializations over a rational function field

The exponential degree takes value two on the variable, so integral
specialization gives points with polynomial coordinates for every
coefficient field, including finite fields.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable (K : Type*) [Field K] {L : Type*} [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]
  {ι : Type} [Finite ι]

/-- The no-root form of Hilbert irreducibility over a rational function
field. All parameters can be specialized to polynomials, avoiding a
prescribed proper hypersurface. -/
theorem exists_polynomial_eval_no_root (p : Polynomial (MvPolynomial ι L))
    (q : MvPolynomial ι L) (hq : q ≠ 0)
    (hs : (p.map (algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L)))).Separable)
    (h : ∀ x : FractionRing (MvPolynomial ι L), Polynomial.aeval x p ≠ 0) :
    ∃ n : ι → K[X], MvPolynomial.eval (algebraMap K[X] L ∘ n) q ≠ 0 ∧
      ∀ b : L, Polynomial.eval₂ (MvPolynomial.eval (algebraMap K[X] L ∘ n)) b p ≠ 0 :=
  exists_integral_eval_no_root (polynomialAbsoluteValue K)
    ⟨X, by rw [polynomialAbsoluteValue_X]; decide⟩ p q hq hs h

/-- Every separable Hilbert set over a rational function field contains
a point with polynomial coordinates. -/
theorem exists_polynomial_mem_hilbertSet (s : Finset (Polynomial (MvPolynomial ι L)))
    (q : MvPolynomial ι L) (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι L)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι L)))).Separable) :
    ∃ a : ι → K[X], algebraMap K[X] L ∘ a ∈ hilbertSet s q :=
  exists_integral_mem_hilbertSet (polynomialAbsoluteValue K)
    ⟨X, by rw [polynomialAbsoluteValue_X]; decide⟩ s q hq hs

end HilbertianFields
