/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Torsion in a finite module and detection by its quotients

A single regular scalar annihilates all the elements killed by localization.
This both allows cancellation modulo torsion and makes it possible to check
that an element vanishes rationally using arbitrarily high finite quotients.
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Classical

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K] [IsNoetherian R V]

/-- For a Noetherian module one denominator kills the entire localization kernel. -/
theorem exists_uniform_annihilator :
    ∃ a : R⁰, ∀ v : V, (1 : K) ⊗ₜ[R] v = 0 → a.val • v = 0 := by
  obtain ⟨a, ha, hreg⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := R) (M := V))
  refine ⟨⟨a, hreg⟩, fun v hv => ?_⟩
  obtain ⟨b, hb, hbv⟩ := (IsLocalizedModule.mem_ker_iff R⁰
    (g := TensorProduct.mk R K V 1) (m := v)).mp hv
  let t : Submodule.torsion R V := ⟨v, ⟨⟨b, hb⟩, hbv⟩⟩
  exact congrArg Subtype.val (Submodule.mem_annihilator.mp ha t (Submodule.mem_top))

/-- Detection modulo torsion. An element whose image at some level `r ≥ n`
is killed by `p^(r-n)`, for each `n`, vanishes after localization. -/
theorem tmul_eq_zero_of_projected_smul {A : ℕ → Type*} [∀ r, AddCommGroup (A r)]
    [∀ r, Module R (A r)] (π : ∀ r, V →ₗ[R] A r) (p : R⁰)
    (hker : ∀ r x, π r x = 0 ↔ ∃ y, p.val ^ (r + 1) • y = x)
    (hsep : ∀ x, (∀ r, π r x = 0) → x = 0)
    (x : V) (hx : ∀ n, ∃ r, n ≤ r ∧ p.val ^ (r - n) • π r x = 0) :
    (1 : K) ⊗ₜ[R] x = 0 := by
  obtain ⟨a, ha⟩ := exists_uniform_annihilator (R := R) (V := V) K
  apply (IsLocalizedModule.mem_ker_iff R⁰ (g := TensorProduct.mk R K V 1) (m := x)).mpr
  refine ⟨a.val, a.property, hsep _ ?_⟩
  intro n
  obtain ⟨r, hr, he⟩ := hx n
  obtain ⟨y, hy⟩ := (hker r (p.val ^ (r - n) • x)).mp (by rw [map_smul, he])
  have ht : p.val ^ (r - n) • (x - p.val ^ (n + 1) • y) = 0 := by
    rw [smul_sub, ← mul_smul, ← pow_add, show r - n + (n + 1) = r + 1 by omega,
      hy, sub_self]
  have hz := ha _ ((IsLocalizedModule.mem_ker_iff R⁰ (g := TensorProduct.mk R K V 1)
    (m := x - p.val ^ (n + 1) • y)).mpr ⟨_, pow_mem p.property _, ht⟩)
  rw [smul_sub, sub_eq_zero] at hz
  rw [hz, map_smul, (hker n _).mpr ⟨y, rfl⟩, smul_zero]

/-- Injectivity of a rational pairing can be checked on the integral left
kernel. The integral target may have torsion. -/
theorem injective_of_localized_pairing {A B : Type*}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (P : A →ₗ[R] B →ₗ[R] V) (t : K ⊗[R] V →ₗ[K] K) (ht : Function.Injective t)
    (Q : K ⊗[R] A →ₗ[K] K ⊗[R] B →ₗ[K] K)
    (hQ : ∀ x y, Q (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y) = t (1 ⊗ₜ[R] P x y))
    (hP : ∀ x, (∀ y, P x y = 0) → (1 : K) ⊗ₜ[R] x = 0) :
    Function.Injective Q := by
  apply (injective_iff_map_eq_zero Q).mpr
  intro u hu
  obtain ⟨⟨x, b⟩, hx⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K A 1) u
  change b.val • u = (1 : K) ⊗ₜ[R] x at hx
  obtain ⟨a, ha⟩ := exists_uniform_annihilator (R := R) (V := V) K
  have hz : (1 : K) ⊗ₜ[R] (a.val • x) = 0 := by
    apply hP
    intro y
    rw [map_smul, LinearMap.smul_apply]
    apply ha
    apply ht
    rw [← hQ, ← hx, LinearMap.map_smul_of_tower, hu, smul_zero, LinearMap.zero_apply, map_zero]
  apply (Submodule.smul_mem_iff_of_isUnit (⊥ : Submodule K (K ⊗[R] A))
    (IsLocalization.map_units K (a * b))).mp
  rw [IsScalarTower.algebraMap_smul, Submonoid.coe_mul, mul_smul, hx, ← TensorProduct.tmul_smul, hz]
  exact Submodule.zero_mem _

end EtaleCohomology.Classical
