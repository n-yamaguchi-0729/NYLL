/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.LocalizedTorsion
public import Nyll.EtaleCohomology.Classical.SequentialExact

/-!
# Transferring a rational vanishing through independent finite comparisons

An intertwiner at each finite level need not respect the reduction maps.
To transport annihilating polynomials, first bound the orders of their
values on the target tower. Finiteness and the bound on the kernels of
reduction suffice. Then detect vanishing on the source after localization.
-/

public section

open scoped TensorProduct nonZeroDivisors
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {R : Type*} [CommRing R] {B : ℕ → Type*}
    [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)] [∀ n, Finite (B n)]

private theorem finite_bound_of_limit_zero (t : ∀ n, B (n + 1) →ₗ[R] B n) (p : R)
    (ht : ∀ n x, t n x = 0 → p • x = 0)
    (D : ∀ n, Module.End R (B n))
    (hd : ∀ n x, t n (D (n + 1) x) = D n (t n x))
    (h : ∀ y : sequentialLimit B (fun n => (t n).toAddMonoidHom), ∀ n, D n (y.val n) = 0)
    (n : ℕ) : ∃ r, n ≤ r ∧ ∀ x, p ^ (r - n) • D r x = 0 := by
  let P := fun r (x : B r) => p ^ (r - n) • D r x = 0
  apply exists_level_of_forall_sections (p := fun r => (t r).toAddMonoidHom) n P
  · intro r hr x hx
    dsimp only [P]
    rw [show r + 1 - n = r - n + 1 by omega, pow_succ', mul_smul]
    apply ht
    rw [map_smul, hd]
    exact hx
  · intro y
    dsimp only [P]
    rw [h y n, smul_zero]

variable {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K]
    [IsNoetherian R V] [IsNoetherian R W]

/-- A rational zero endomorphism on the target forces rational vanishing
on the source. The maps between finite levels need only be injective and
intertwine the specified operators at that level. -/
theorem baseChange_eq_zero_of_level_embeddings
    (π : ∀ n, V →ₗ[R] A n) (σ : ∀ n, W →ₗ[R] B n) (t : ∀ n, B (n + 1) →ₗ[R] B n)
    (p : R⁰) (hπ : ∀ n x, π n x = 0 ↔ ∃ y, p.val ^ (n + 1) • y = x)
    (hs : ∀ x, (∀ n, π n x = 0) → x = 0)
    (hσ : ∀ y : sequentialLimit B (fun n => (t n).toAddMonoidHom), ∃ w, ∀ n, σ n w = y.val n)
    (ht : ∀ n x, t n x = 0 → p.val • x = 0)
    (S : Module.End R V) (T : Module.End R W) (D : ∀ n, Module.End R (B n))
    (hd : ∀ n x, t n (D (n + 1) x) = D n (t n x))
    (hT : ∀ n x, σ n (T x) = D n (σ n x))
    (e : ∀ n, A n →ₗ[R] B n) (he : ∀ n, Function.Injective (e n))
    (hS : ∀ n x, e n (π n (S x)) = D n (e n (π n x)))
    (h : T.baseChange K = 0) : S.baseChange K = 0 := by
  obtain ⟨d, hd'⟩ := exists_uniform_annihilator (R := R) (V := W) K
  have hz (w : W) : d.val • T w = 0 := by
    apply hd'
    rw [← LinearMap.baseChange_tmul, h, LinearMap.zero_apply]
  have hD := finite_bound_of_limit_zero t p.val ht (fun n => d.val • D n)
    (by
      intro n x
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, hd])
    (by
      intro y n
      obtain ⟨w, hw⟩ := hσ y
      rw [← hw, LinearMap.smul_apply, ← hT, ← map_smul, hz, map_zero])
  have hV (x : V) : (1 : K) ⊗ₜ[R] S x = 0 := by
    apply (IsLocalization.map_units K d).smul_left_cancel.mp
    rw [smul_zero, IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul]
    apply tmul_eq_zero_of_projected_smul K π p hπ hs
    intro n
    obtain ⟨r, hr, hr'⟩ := hD n
    refine ⟨r, hr, (he r) ?_⟩
    rw [map_smul, map_smul, map_smul, map_zero, hS]
    exact hr' (e r (π r x))
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    have hx := congrArg (fun y => a • y) (hV x)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, smul_zero] at hx
    rw [LinearMap.baseChange_tmul, LinearMap.zero_apply, hx]

end EtaleCohomology
