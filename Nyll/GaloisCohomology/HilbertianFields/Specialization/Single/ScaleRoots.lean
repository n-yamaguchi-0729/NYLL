/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Encoding the exceptional locus by scaling roots

Scaling the roots by a nonzero field element preserves irreducibility
and separability. If the scaling factor vanishes upon specialization,
a monic polynomial of degree at least two specializes to a reducible
power of the variable.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {F : Type*} [Field F]

/-- Scaling by a nonzero field element preserves irreducibility in both
directions, since it is a multiplicative equivalence of polynomials. -/
theorem irreducible_scaleRoots_iff (p : F[X]) {r : F} (hr : r ≠ 0) :
    Irreducible (p.scaleRoots r) ↔ Irreducible p := by
  let e : F[X] ≃* F[X] :=
    { toFun := fun f ↦ f.scaleRoots r
      invFun := fun f ↦ f.scaleRoots r⁻¹
      left_inv := fun _ ↦ by simp only [← scaleRoots_mul, mul_inv_cancel₀ hr, scaleRoots_one]
      right_inv := fun _ ↦ by simp only [← scaleRoots_mul, inv_mul_cancel₀ hr, scaleRoots_one]
      map_mul' := fun p q ↦ mul_scaleRoots_of_noZeroDivisors p q r }
  exact MulEquiv.irreducible_iff e

/-- Scaling all roots of a monic separable irreducible polynomial by
a nonzero field element gives another separable polynomial. -/
theorem separable_scaleRoots {p : F[X]} (hm : p.Monic)
    (hi : Irreducible p) (hs : p.Separable) {r : F} (hr : r ≠ 0) :
    (p.scaleRoots r).Separable := by
  obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero (SeparableClosure F) p
    (degree_pos_of_ne_zero_of_nonunit hi.ne_zero hi.not_isUnit).ne' hs
  rw [minpoly.eq_of_irreducible_of_monic hi hx hm,
    ← IsIntegrallyClosed.minpoly_smul hr (Algebra.IsIntegral.isIntegral x)]
  exact Algebra.IsSeparable.isSeparable F _

/-- A scalar appearing in an irreducible scaled polynomial of degree at
least two must be nonzero. -/
theorem irreducible_scaleRoots_iff_ne_zero {p : F[X]} (hm : p.Monic)
    (hd : 2 ≤ p.natDegree) (r : F) :
    Irreducible (p.scaleRoots r) ↔ r ≠ 0 ∧ Irreducible p := by
  by_cases hr : r = 0
  · rw [hr, scaleRoots_zero, hm.leadingCoeff, one_smul]
    exact iff_of_false (not_irreducible_pow (by omega)) (fun h ↦ h.1 rfl)
  rw [irreducible_scaleRoots_iff _ hr, and_iff_right hr]

/-- Irreducibility after specialization of a root scaling is precisely
avoidance of the vanishing locus together with the original irreducibility. -/
theorem irreducible_map_scaleRoots_iff {R : Type*} [CommRing R]
    {p : R[X]} (hm : p.Monic) (hd : 2 ≤ p.natDegree) (q : R) (j : R →+* F) :
    Irreducible ((p.scaleRoots q).map j) ↔ j q ≠ 0 ∧ Irreducible (p.map j) := by
  rw [map_scaleRoots _ _ _ (by rw [hm.leadingCoeff, map_one]; exact one_ne_zero)]
  exact irreducible_scaleRoots_iff_ne_zero (hm.map _) (by rw [hm.natDegree_map]; exact hd) _

end HilbertianFields
