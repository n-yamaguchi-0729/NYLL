/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Irreducible
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Stability
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# The generic Kummer extension

When the ground field contains a primitive `n`-th root of unity for
`n > 0`, the Galois group of `X^n - T` is cyclic of order `n`.
The same description holds after every extension of the constant field.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K : Type*} [Field K] {n : ℕ} [NeZero n] {ζ : K}

/-- Fried–Jarden, Example 18.2.5(b). The generic Kummer equation is
irreducible and separable and its Galois group is cyclic of order `n`.
The primitive root hypothesis implies that the characteristic does not
divide `n`. -/
theorem generic_kummer (hζ : IsPrimitiveRoot ζ n) :
    let f := genericPolynomial (X ^ n - C (MvPolynomial.X () : MvPolynomial Unit K))
    Irreducible f ∧ f.Separable ∧ Nonempty (f.Gal ≃* Multiplicative (ZMod n)) := by
  let R := MvPolynomial Unit K
  let F := FractionRing R
  let t : F := algebraMap R F (MvPolynomial.X ())
  have hi : Irreducible (X ^ n - C (MvPolynomial.X () : R)) := by
    simpa only [Polynomial.map_pow, map_X] using irreducible_sub_parameter (X ^ n : K[X])
  have hi' : Irreducible (X ^ n - C t) := by
    have h := (monic_X_pow_sub_C _ (NeZero.ne n)).irreducible_iff_irreducible_map_fraction_map
      (K := F) |>.mp hi
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at h
  let φ := (algebraMap R F).comp MvPolynomial.C
  have hζ' : IsPrimitiveRoot (φ ζ) n := hζ.map_of_injective φ.injective
  dsimp only [genericPolynomial]
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  let L := (X ^ n - C t).SplittingField
  let e : Gal(L/F) ≃* Multiplicative (ZMod n) := autEquivZmod hi' L hζ'
  exact ⟨hi', separable_X_pow_sub_C_of_irreducible
    ⟨φ ζ, (mem_primitiveRoots (NeZero.pos n)).mpr hζ'⟩ t hi', ⟨e⟩⟩

/-- Extension of constants leaves the order of the Galois group of
the generic Kummer equation unchanged. -/
theorem kummer_stable (hζ : IsPrimitiveRoot ζ n) (L : Type*) [Field L] [Algebra K L] :
    let f := X ^ n - C (MvPolynomial.X () : MvPolynomial Unit K)
    Nat.card (genericPolynomial (f.map (MvPolynomial.map (algebraMap K L)))).Gal =
      Nat.card (genericPolynomial f).Gal := by
  dsimp only
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, MvPolynomial.map_X]
  obtain ⟨e⟩ := (generic_kummer hζ).2.2
  obtain ⟨d⟩ := (generic_kummer (hζ.map_of_injective (algebraMap K L).injective)).2.2
  exact Nat.card_congr (d.trans e.symm).toEquiv

end HilbertianFields
