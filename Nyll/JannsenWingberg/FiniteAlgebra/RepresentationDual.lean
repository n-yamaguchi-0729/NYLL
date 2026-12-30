/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Prod

/-! # Duals of the regular representation and of products -/

public section

namespace Representation

open scoped MonoidAlgebra

/-- The standard permutation basis identifies the finite regular representation
with its contragredient. -/
noncomputable def leftRegularEquivDual (k G : Type*) [CommSemiring k] [Group G] [Finite G] :
    (leftRegular k G).Equiv (leftRegular k G).dual := by
  classical
  let b := MonoidAlgebra.basis G k
  let ρ := leftRegular k G
  have hBasis (g i : G) : ρ g (b i) = b (g * i) := ofMulAction_single g i 1
  refine Representation.Equiv.mk b.toDualEquiv fun g => b.ext fun i => b.ext fun j => ?_
  change b.toDualEquiv (ρ g (b i)) (b j) = b.toDualEquiv (b i) (ρ g⁻¹ (b j))
  rw [hBasis, hBasis]
  change b.dualBasis (g * i) (b j) = b.dualBasis i (b (g⁻¹ * j))
  rw [b.dualBasis_apply_self, b.dualBasis_apply_self]
  have h : g⁻¹ * j = i ↔ j = g * i := inv_mul_eq_iff_eq_mul
  rw [h]

/-- The dual of a finite product is the product of the dual representations. -/
noncomputable def dualProdEquiv {k G V W : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.dual.prod σ.dual).Equiv (ρ.prod σ).dual := by
  refine Representation.Equiv.mk (LinearMap.coprodEquiv k) fun g => ?_
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  rfl

/-- The inverse dual-product map restricts the same functional to each factor. -/
theorem dualProdEquiv_symm_apply {k G V W : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    (f : Module.Dual k (V × W)) :
    (dualProdEquiv ρ σ).symm f =
      (f.comp (LinearMap.inl k V W), f.comp (LinearMap.inr k V W)) := (rfl)

/-- Contravariant transport of a representation equivalence to the duals. -/
def Equiv.dual {k G V W : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    σ.dual.Equiv ρ.dual := by
  refine Representation.Equiv.mk e.toLinearEquiv.dualMap fun g => ?_
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change f (σ g⁻¹ (e x)) = f (e (ρ g⁻¹ x))
  exact congrArg f (DFunLike.congr_fun (e.isIntertwining' g⁻¹) x).symm

/-- The dual equivalence evaluates by precomposition with the original equivalence. -/
theorem Equiv.dual_apply {k G V W : Type*} [CommSemiring k] [Group G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (f : Module.Dual k W) (v : V) :
    e.dual f v = f (e.toLinearEquiv v) := (rfl)

/-- An equivalence in each factor gives an equivalence of product representations. -/
@[expose] noncomputable def Equiv.prodCongr {k G V W V' W' : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid V'] [AddCommMonoid W']
    [Module k V] [Module k W] [Module k V'] [Module k W']
    {ρ : Representation k G V} {σ : Representation k G W}
    {ρ' : Representation k G V'} {σ' : Representation k G W'}
    (f : ρ.Equiv ρ') (g : σ.Equiv σ') : (ρ.prod σ).Equiv (ρ'.prod σ') :=
  Representation.Equiv.mk (f.toLinearEquiv.prodCongr g.toLinearEquiv) fun t =>
    LinearMap.ext fun x => Prod.ext (DFunLike.congr_fun (f.isIntertwining' t) x.1)
      (DFunLike.congr_fun (g.isIntertwining' t) x.2)

/-- The dual of a scalar character acts by the inverse scalar character. -/
def dualScalarEquiv {k G : Type*} [CommSemiring k] [Group G]
    (ρ σ : Representation k G k) (χ : G → k)
    (hρ : ∀ g a, ρ g a = χ g * a) (hσ : ∀ g a, σ g a = χ g⁻¹ * a) :
    ρ.dual.Equiv σ := by
  refine Representation.Equiv.mk (LinearMap.ringLmapEquivSelf k k k) fun g => ?_
  apply LinearMap.ext
  intro f
  change f (ρ g⁻¹ 1) = σ g (f 1)
  rw [hρ, hσ, ← smul_eq_mul, map_smul]
  exact smul_eq_mul _ _

/-- The scalar dual equivalence evaluates the original functional at one. -/
theorem dualScalarEquiv_apply {k G : Type*} [CommSemiring k] [Group G]
    (ρ σ : Representation k G k) (χ : G → k)
    (hρ : ∀ g a, ρ g a = χ g * a) (hσ : ∀ g a, σ g a = χ g⁻¹ * a)
    (f : Module.Dual k k) :
    dualScalarEquiv ρ σ χ hρ hσ f = f 1 := (rfl)

end Representation
