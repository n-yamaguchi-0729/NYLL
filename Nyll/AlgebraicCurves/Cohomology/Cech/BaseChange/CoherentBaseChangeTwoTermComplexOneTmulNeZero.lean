/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange

/-! # A cyclic kernel generator survives every nonzero algebra -/

@[expose] public section

universe u

open TensorProduct

namespace CoherentBaseChange.TwoTermComplex

/-- A nonzero weight vector in the algebra detects the kernel generator.
Project a free generator of the extended kernel to the weight space. -/
private theorem detects {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : TwoTermComplex.{u, u} R) (g : G.C0)
    (span : ∀ x, G.d x = 0 → ∃ r : R, x = r • g)
    (basis : G.H0 A ≃ₗ[A] A) (π : A →ₗ[R] R)
    (w : A) (ne : w ≠ 0) (weight : ∀ a : A, w * a = π a • w) :
    (w ⊗ₜ[R] g : A ⊗[R] G.C0) ≠ 0 := by
  let p := (TensorProduct.lid R G.C0).toLinearMap ∘ₗ π.rTensor G.C0
  let q := (TensorProduct.lid R G.C1).toLinearMap ∘ₗ π.rTensor G.C1
  have project (x : A ⊗[R] G.C0) :
      G.d (p x) = q (G.d.baseChange A x) ∧ w • x = w ⊗ₜ[R] p x := by
    induction x using TensorProduct.inductionOn with
    | tmul a m =>
      simp only [p, q, LinearMap.comp_apply, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, LinearMap.baseChange_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, weight, TensorProduct.smul_tmul,
        map_smul, and_self]
    | add x y hx hy =>
      simp only [map_add, smul_add, tmul_add, hx.1, hy.1, hx.2, hy.2, and_self]
  let z := basis.symm 1
  obtain ⟨comm, scale⟩ := project z
  rw [LinearMap.mem_ker.mp z.property, map_zero] at comm
  obtain ⟨r, hr⟩ := span _ comm
  intro vanishes
  have killed : w • z = 0 := by
    apply Subtype.ext
    change w • z.val = 0
    rw [scale, hr, tmul_smul, vanishes, smul_zero]
  apply ne
  have hw := congrArg basis killed
  rw [map_smul, show basis z = 1 from basis.apply_symm_apply _, smul_eq_mul,
    mul_one, map_zero] at hw
  exact hw

open TrivSqZeroExt in
theorem one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv
    {R : Type u} [CommRing R] (G : CoherentBaseChange.TwoTermComplex.{u, u} R) (g₀ : G.C0)
    (hker : ∀ x : G.C0, G.d x = 0 → ∃ r : R, x = r • g₀)
    (hH0 : ∀ (C : Type u) [CommRing C] [Algebra R C], Nonempty (G.H0 C ≃ₗ[C] C))
    (C : Type u) [CommRing C] [Algebra R C] [Nontrivial C] :
    ((1 : C) ⊗ₜ[R] g₀ : C ⊗[R] G.C0) ≠ 0 := by
  let : Module Rᵐᵒᵖ C := Module.compHom C ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R C := ⟨fun _ _ => rfl⟩
  have : IsScalarTower R Rᵐᵒᵖ C := ⟨fun r a c => mul_smul r (MulOpposite.unop a) c⟩
  have : SMulCommClass R Rᵐᵒᵖ C := ⟨fun r a c => smul_comm r (MulOpposite.unop a) c⟩
  let w : TrivSqZeroExt R C := TrivSqZeroExt.inr (1 : C)
  have ne : w ≠ 0 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h : (1 : C) = 0)
  obtain ⟨basis⟩ := hH0 (TrivSqZeroExt R C)
  have weight (a : TrivSqZeroExt R C) : w * a = a.fst • w := by
    rw [mul_comm]
    apply TrivSqZeroExt.ext
    · change a.fst * (0 : R) = a.fst • (0 : R)
      rw [mul_zero, smul_zero]
    · change a.fst • (1 : C) + (0 : R) • a.snd = a.fst • (1 : C)
      rw [zero_smul, add_zero]
  intro h
  apply detects G g₀ hker basis (fstHom R R C).toLinearMap w ne weight
  exact (congrArg ((inrHom R C).rTensor G.C0) h).trans (map_zero _)

end CoherentBaseChange.TwoTermComplex
