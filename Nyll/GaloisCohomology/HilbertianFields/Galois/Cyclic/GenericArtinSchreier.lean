/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.ArtinSchreier
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Irreducible
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Stability
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The generic Artin–Schreier extension

The Galois group of `X^p - X - T` is cyclic of order `p` in
characteristic `p`, over every extension of the constant field.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial ValuationTheory.DiscreteValuationField

variable (K : Type*) [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- Fried–Jarden, Example 18.2.5(c). The generic Artin–Schreier equation
is irreducible, separable, and has cyclic Galois group of order `p`. -/
theorem generic_artinSchreier :
    let f := genericPolynomial (artinSchreierPolynomial p (MvPolynomial.X () : MvPolynomial Unit K))
    Irreducible f ∧ f.Separable ∧ Nonempty (f.Gal ≃* Multiplicative (ZMod p)) := by
  let R := MvPolynomial Unit K
  let F := FractionRing R
  let t : F := algebraMap R F (MvPolynomial.X ())
  have hi : Irreducible (artinSchreierPolynomial p (MvPolynomial.X () : R)) := by
    have h := irreducible_sub_parameter (X ^ p - X : K[X])
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X] at h
    exact h
  have hi' : Irreducible (artinSchreierPolynomial p t) := by
    have h := (artinSchreierPolynomial_monic p hp.out.one_lt _)
      |>.irreducible_iff_irreducible_map_fraction_map (K := F) |>.mp hi
    rwa [artinSchreierPolynomial, Polynomial.map_sub, Polynomial.map_sub,
      Polynomial.map_pow, map_X, map_C] at h
  have : CharP F p := charP_of_injective_algebraMap (IsFractionRing.injective R F) p
  dsimp only [genericPolynomial, artinSchreierPolynomial]
  rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  exact ⟨hi', artinSchreierPolynomial_separable p t, gal_artinSchreier_equiv p hi'⟩

/-- Extension of constants leaves the order of the Galois group
of the generic Artin–Schreier equation unchanged. -/
theorem artinSchreier_stable (L : Type*) [Field L] [Algebra K L] :
    let f := artinSchreierPolynomial p (MvPolynomial.X () : MvPolynomial Unit K)
    Nat.card (genericPolynomial (f.map (MvPolynomial.map (algebraMap K L)))).Gal =
      Nat.card (genericPolynomial f).Gal := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  dsimp only [artinSchreierPolynomial]
  rw [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, MvPolynomial.map_X]
  obtain ⟨e⟩ := (generic_artinSchreier K p).2.2
  obtain ⟨d⟩ := (generic_artinSchreier L p).2.2
  exact Nat.card_congr (d.trans e.symm).toEquiv

end HilbertianFields
