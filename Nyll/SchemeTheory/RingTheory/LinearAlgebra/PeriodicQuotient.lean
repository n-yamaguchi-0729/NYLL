/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Eigenvectors in an exact sequence with a periodic scalar quotient -/

public section

universe u v

open Function Module

namespace LinearMap

variable {K : Type u} [Field K] {P : Type v} [AddCommGroup P] [Module K P]
    {V : Type*} [AddCommGroup V] [Module K V]
    {W : Type*} [AddCommGroup W] [Module K W]
    {B : Module.End K P} {T : Module.End K V} {q : K}
    (j : P →ₗ[K] V) (R : V →ₗ[K] W) (hj : Injective j) (hex : j.range = R.ker)
    (hT : ∀ y, T (j y) = j (B y))

include hj hex hT in
/-- Eigenvectors with eigenvalue not represented on the periodic quotient
come from eigenvectors of the submodule with the same eigenvalue. -/
theorem exists_eigenvector_of_periodic_quotient
    {n : ℕ} (hp : ∀ x, R ((T ^ n) x) = q ^ n • R x)
    {r : K} (hr : r ^ n ≠ q ^ n) {x : V} (hx : x ≠ 0) (he : T x = r • x) :
    ∃ y : P, y ≠ 0 ∧ B y = r • y ∧ j y = x := by
  have hpow (m : ℕ) : (T ^ m) x = r ^ m • x := by
    induction m with
    | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]
  have h := hp x
  rw [hpow, map_smul] at h
  have hv : x ∈ R.ker := by
    rw [LinearMap.mem_ker]
    exact (smul_eq_zero.mp ((sub_smul _ _ _).trans (sub_eq_zero.mpr h))).resolve_left
      (sub_ne_zero.mpr hr)
  rw [← hex] at hv
  obtain ⟨y, rfl⟩ := hv
  exact ⟨y, fun hy ↦ hx (hy ▸ map_zero j),
    hj ((hT y).symm.trans (he.trans (map_smul j r y).symm)), rfl⟩

include hex hT in
/-- An eigenvector on the quotient lifts to the same eigenvalue if it
is absent from the finite-dimensional submodule. -/
theorem exists_lift_eigenvector_of_no_eigenvalue [Module.Finite K P]
    (hb : ∀ y, B y = q • y → y = 0) (x : V) (hx : R (T x) = q • R x) :
    ∃ v : V, T v = q • v ∧ R v = R x := by
  let S : Module.End K P := B - q • LinearMap.id
  have hi : Injective S := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact hb y (sub_eq_zero.mp hy)
  have hv : q • x - T x ∈ j.range := by
    rw [hex, LinearMap.mem_ker, map_sub, map_smul, hx, sub_self]
  obtain ⟨z, hz⟩ := hv
  obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hi z
  have he : j (B y) - q • j y = q • x - T x := by
    rw [← map_smul, ← map_sub]
    exact (congrArg j hy).trans hz
  refine ⟨x + j y, ?_, ?_⟩
  · rw [map_add, hT, smul_add, ← sub_add_cancel (j (B y)) (q • j y), he,
      ← add_assoc, add_comm (T x), sub_add_cancel]
  have hzero : R (j y) = 0 := LinearMap.mem_ker.mp (hex ▸ j.mem_range_self y)
  rw [map_add, hzero, add_zero]

end LinearMap
