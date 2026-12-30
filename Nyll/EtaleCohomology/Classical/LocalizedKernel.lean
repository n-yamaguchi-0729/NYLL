/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.BaseChange

/-!
# Clearing denominators in the kernel of a localized map

The image of an integral representative in the target may have torsion.
A second denominator clears that torsion, without any finiteness condition
on the target.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Classical

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K]

/-- Every element of a localized kernel admits a numerator in the original kernel. -/
theorem exists_numerator_in_kernel (f : V →ₗ[R] W) (u : K ⊗[R] V)
    (hu : f.baseChange K u = 0) :
    ∃ (d : R⁰) (x : V), f x = 0 ∧ algebraMap R K d.val • u = (1 : K) ⊗ₜ[R] x := by
  obtain ⟨⟨x, b⟩, hx⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K V 1) u
  change b.val • u = (1 : K) ⊗ₜ[R] x at hx
  have hv : (1 : K) ⊗ₜ[R] f x = 0 := by
    change f.baseChange K ((1 : K) ⊗ₜ[R] x) = 0
    rw [← hx, LinearMap.map_smul_of_tower, hu, smul_zero]
  obtain ⟨a, ha, h⟩ := (IsLocalizedModule.mem_ker_iff R⁰
    (g := TensorProduct.mk R K W 1) (m := f x)).mp hv
  refine ⟨⟨a, ha⟩ * b, a • x, (map_smul f a x).trans h, ?_⟩
  rw [IsScalarTower.algebraMap_smul, Submonoid.coe_mul, mul_smul, hx,
    ← TensorProduct.tmul_smul]

end EtaleCohomology.Classical
