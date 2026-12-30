/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Generic fibers of polynomial maps

For an arbitrary polynomial `f`, the equation `f(X) - T` is irreducible
in the bivariate polynomial ring. Swap the variables to make it linear
in the outer variable with invertible leading coefficient.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

/-- Irreducibility of the generic fiber before passing to the field
of rational functions in the parameter. -/
theorem irreducible_sub_parameter {K : Type*} [Field K] (f : K[X]) :
    Irreducible (f.map MvPolynomial.C - C (MvPolynomial.X () : MvPolynomial Unit K)) := by
  let e := (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv
  have he : e.toRingHom.comp MvPolynomial.C = C := by
    apply RingHom.ext
    intro a
    exact MvPolynomial.eval₂_C _ _ _
  have hx : e.toRingHom (MvPolynomial.X ()) = X := MvPolynomial.eval₂_X _ _ _
  apply (MulEquiv.irreducible_iff (mapEquiv e)).mp
  rw [mapEquiv_apply, ← RingEquiv.toRingHom_eq_coe, Polynomial.map_sub, map_map, he, map_C, hx]
  apply (MulEquiv.irreducible_iff Bivariate.swap).mp
  rw [map_sub, Bivariate.swap_map_C, Bivariate.swap_X, ← neg_sub]
  have hi : Irreducible (-1 * (X - C f)) :=
    irreducible_mul_iff.mpr (.inr ⟨irreducible_X_sub_C f, (isUnit_one : IsUnit (1 : K[X][X])).neg⟩)
  exact (congrArg Irreducible (neg_one_mul (X - C f))).mp hi

end HilbertianFields
