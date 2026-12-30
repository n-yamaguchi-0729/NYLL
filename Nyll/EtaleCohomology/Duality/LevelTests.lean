/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Duality.LocalizedPairing

/-!
# Testing extension after passage from finite to rational coefficients

The pairing at each level takes values in top cohomology at that level.
We localize their product, so there is no need to construct transition
maps on a dualizing system. A uniform lifting exponent on the boundary
and a uniform annihilator on top cohomology are sufficient.
-/

@[expose] public noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Duality

variable {R A B V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup V] [Module R V]
    {X Y T : ℕ → Type*} [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module R (Y n)]
    [∀ n, AddCommGroup (T n)] [∀ n, Module R (T n)]
    (π : ∀ n, A →ₗ[R] X n) (σ : ∀ n, B →ₗ[R] Y n)
    (P : ∀ n, X n →ₗ[R] Y n →ₗ[R] T n)

/-- Evaluation of independent pairings on the projected arguments. -/
def levelTests : A →ₗ[R] B →ₗ[R] ∀ n, T n where
  toFun x := LinearMap.pi fun n => (P n (π n x)).comp (σ n)
  map_add' x y := by
    ext z n
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, map_add, LinearMap.add_apply,
      Pi.add_apply]
  map_smul' c x := by
    ext z n
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, RingHom.id_apply]

variable (K : Type*) [CommRing K] [Algebra R K] [IsLocalization R⁰ K]

/-- The simultaneous test is exact rationally, even if the projections
of integral classes to finite levels are not onto. -/
theorem mem_range_iff_levelTests_zero [Module.Finite R B]
    (r : V →ₗ[R] A) (d : R⁰) (hd : ∀ n y, ∃ b, σ n b = d.val • y)
    (hr : ∀ x, x ∈ LinearMap.range r ↔ ∀ n y, P n (π n x) y = 0)
    (x : K ⊗[R] A) :
    x ∈ LinearMap.range (r.baseChange K) ↔
      ∀ y, extendPairing K (levelTests π σ P) x y = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ y
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => rw [map_add, map_add, LinearMap.add_apply, hz, hw, add_zero]
    | tmul k v =>
      induction y using TensorProduct.inductionOn with
      | add y z hy hz => rw [map_add, hy, hz, add_zero]
      | tmul l b =>
        have hv : levelTests π σ P (r v) b = 0 :=
          funext fun n => (hr _).mp (LinearMap.mem_range_self r v) n (σ n b)
        rw [LinearMap.baseChange_tmul, extendPairing_tmul, hv, TensorProduct.tmul_zero]
  · refine mem_range_of_extendPairing_eq_zero K r _ d ?_ x
    intro v hv
    apply (hr _).mpr
    intro n y
    obtain ⟨b, hb⟩ := hd n y
    have h : P n (π n v) (σ n b) = 0 := congrFun (hv b) n
    rw [hb, map_smul] at h
    rw [map_smul, map_smul, LinearMap.smul_apply, h]

/-- Equivariance at all levels up to a single regular scalar implies
exact equivariance on the rational pairing. -/
theorem levelTests_equivariant (F : Module.End R A) (G : Module.End R B) (c : R)
    (d : R⁰)
    (h : ∀ x y n, d.val • P n (π n (F x)) (σ n (G y)) =
      d.val • c • P n (π n x) (σ n y)) (x : K ⊗[R] A) (y : K ⊗[R] B) :
    extendPairing K (levelTests π σ P) (F.baseChange K x) (G.baseChange K y) =
      algebraMap R K c • extendPairing K (levelTests π σ P) x y := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz =>
    rw [map_add, map_add, LinearMap.add_apply, hx, hz, map_add, LinearMap.add_apply, smul_add]
  | tmul k a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz, map_add, smul_add]
    | tmul l b =>
      have hh : d.val • levelTests π σ P (F a) (G b) = d.val • c • levelTests π σ P a b :=
        funext (h a b)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, extendPairing_tmul,
        extendPairing_tmul, IsScalarTower.algebraMap_smul]
      apply (IsLocalization.map_units K d).smul_left_cancel.mp
      rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul,
        ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, hh]

end EtaleCohomology.Duality
