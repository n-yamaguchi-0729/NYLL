/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Reciprocal eigenvalues for similitudes of a perfect pairing -/

public section

universe u v

open Function

namespace LinearMap

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

/-- A perfect pairing on a finite-dimensional space sends an
eigenvector of a similitude to a functional annihilating the
image of the operator shifted by the reciprocal eigenvalue.
This gives the reciprocal eigenvector over the original field. -/
theorem exists_reciprocal_eigenvector [FiniteDimensional K V]
    (B : V ≃ₗ[K] Module.Dual K V) (T : V →ₗ[K] V) {q t : K}
    (hB : ∀ x y, B (T x) (T y) = q * B x y) (ht : t ≠ 0)
    {x : V} (hx : x ≠ 0) (hTx : T x = t • x) :
    ∃ y : V, y ≠ 0 ∧ T y = (q / t) • y := by
  let R := T - (q / t) • LinearMap.id
  have h (v : V) : B x (R v) = 0 := by
    have h1 := hB x v
    rw [hTx, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    change B x (T v - (q / t) • v) = 0
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero]
    apply mul_left_cancel₀ ht
    rw [h1, ← mul_assoc, mul_div_cancel₀ _ ht]
  by_contra! he
  have hi : Injective R := by
    intro y z hy
    apply sub_eq_zero.mp
    by_contra hne
    have hz : R (y - z) = 0 := by rw [map_sub, hy, sub_self]
    exact he (y - z) hne (sub_eq_zero.mp hz)
  have hs : Surjective R := LinearMap.injective_iff_surjective.mp hi
  apply hx
  apply B.injective
  rw [map_zero]
  apply LinearMap.ext
  intro y
  obtain ⟨v, rfl⟩ := hs y
  exact h v

end LinearMap
