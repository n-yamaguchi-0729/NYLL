/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Boundary tests with values in an unrestricted product

Extend a bilinear map by scalars, allowing the target to be a product
of finite-level cohomology groups. The right input module is finite.
Hence vanishing on each integral argument after localization supplies
one denominator valid for every argument simultaneously. No relation
between the traces at successive finite levels is needed.
-/

@[expose] public noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Duality

variable {R A B T : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup T] [Module R T]
    (K : Type*) [CommRing K] [Algebra R K]

/-- Scalar extension of a pairing with an arbitrary target module. -/
def extendPairing (P : A →ₗ[R] B →ₗ[R] T) :
    (K ⊗[R] A) →ₗ[K] (K ⊗[R] B) →ₗ[K] K ⊗[R] T :=
  TensorProduct.curry (((TensorProduct.lift P).baseChange K).comp
    (TensorProduct.AlgebraTensorModule.distribBaseChange R K A B).symm.toLinearMap)

/-- Evaluation on pure tensors in both entries. -/
theorem extendPairing_tmul (P : A →ₗ[R] B →ₗ[R] T) (r s : K) (x : A) (y : B) :
    extendPairing K P (r ⊗ₜ[R] x) (s ⊗ₜ[R] y) = (r * s) ⊗ₜ[R] P x y := by
  change (TensorProduct.lift P).baseChange K
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R K A B).symm
      ((r ⊗ₜ[R] x) ⊗ₜ[K] (s ⊗ₜ[R] y))) = _
  rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul,
    LinearMap.baseChange_tmul, TensorProduct.lift.tmul]

variable [IsLocalization R⁰ K]

/-- A map from a finite module which vanishes pointwise after localization
is killed by a single denominator, even for a non-Noetherian target. -/
theorem exists_annihilator_of_tmul_zero [Module.Finite R B] (f : B →ₗ[R] T)
    (h : ∀ y, (1 : K) ⊗ₜ[R] f y = 0) :
    ∃ d : R⁰, ∀ y, d.val • f y = 0 := by
  have ht : Module.IsTorsion R (LinearMap.range f) := by
    rintro ⟨_, y, rfl⟩
    obtain ⟨a, ha, he⟩ := (IsLocalizedModule.mem_ker_iff R⁰
      (g := TensorProduct.mk R K T 1) (m := f y)).mp (h y)
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  obtain ⟨d, hd, hn⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  exact ⟨⟨d, hn⟩, fun y => congrArg Subtype.val
    (Submodule.mem_annihilator.mp hd (f.rangeRestrict y) Submodule.mem_top)⟩

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- A rational class extends when the integral boundary test detects
extension up to a fixed denominator. -/
theorem mem_range_of_extendPairing_eq_zero [Module.Finite R B]
    (r : V →ₗ[R] A) (P : A →ₗ[R] B →ₗ[R] T)
    (d : R⁰) (hd : ∀ x, (∀ y, P x y = 0) → d.val • x ∈ LinearMap.range r)
    (x : K ⊗[R] A) (hx : ∀ y, extendPairing K P x y = 0) :
    x ∈ LinearMap.range (r.baseChange K) := by
  obtain ⟨⟨v, b⟩, hv⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K A 1) x
  change b.val • x = (1 : K) ⊗ₜ[R] v at hv
  have h (y : B) : (1 : K) ⊗ₜ[R] P v y = 0 := by
    have he := extendPairing_tmul K P 1 1 v y
    rw [one_mul, ← hv, LinearMap.map_smul_of_tower, LinearMap.smul_apply, hx, smul_zero] at he
    exact he.symm
  obtain ⟨a, ha⟩ := exists_annihilator_of_tmul_zero K (P v) h
  obtain ⟨w, hw⟩ := hd (a.val • v) (fun y => by rw [map_smul, LinearMap.smul_apply, ha])
  apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units K (d * (a * b)))).mp
  rw [IsScalarTower.algebraMap_smul, Submonoid.coe_mul, Submonoid.coe_mul,
    mul_smul, mul_smul, hv]
  exact ⟨(1 : K) ⊗ₜ[R] w, by rw [LinearMap.baseChange_tmul, hw,
    TensorProduct.tmul_smul, TensorProduct.tmul_smul]⟩

end EtaleCohomology.Duality
