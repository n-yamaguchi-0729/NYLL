/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRepresentationRecognition

/-! # Cancelling common finite representation factors -/

public section

namespace Representation

variable {k G V W B : Type*} [CommRing k] [Monoid G]
variable [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
variable [AddCommMonoid B] [Module k B]
variable (ρ : Representation k G V) (σ : Representation k G W)
variable (τ : Representation k G B)

private noncomputable def prodSourceIntertwiningEquiv :
    (ρ.prod σ).IntertwiningMap τ ≃ (ρ.IntertwiningMap τ) × (σ.IntertwiningMap τ) :=
  { toFun := fun f => (f.comp (IntertwiningMap.inl k ρ σ), f.comp (IntertwiningMap.inr k ρ σ))
    invFun := fun f => f.1.comp (IntertwiningMap.fst k ρ σ) + f.2.comp (IntertwiningMap.snd k ρ σ)
    left_inv := by
      intro f
      apply IntertwiningMap.ext
      apply LinearMap.ext
      intro x
      change f (x.1, 0) + f (0, x.2) = f x
      rw [← map_add]
      exact congrArg f (Prod.ext (add_zero x.1) (zero_add x.2))
    right_inv := by
      intro f
      apply Prod.ext <;> apply IntertwiningMap.ext <;> apply LinearMap.ext
      · intro x
        change f.1 x + f.2 0 = f.1 x
        rw [map_zero, add_zero]
      · intro x
        change f.1 0 + f.2 x = f.2 x
        rw [map_zero, zero_add] }

universe u v w x

/-- An isomorphism after adding a common finite representation identifies the original
finite representations. -/
theorem nonempty_equiv_of_prod_left {k : Type u} [CommRing k]
    {G : Type v} [Monoid G] {V W : Type w} {C : Type x}
    [AddCommMonoid V] [Module k V] [Finite V]
    [AddCommMonoid W] [Module k W] [Finite W] [AddCommMonoid C] [Module k C] [Finite C]
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G C}
    (e : (τ.prod ρ).Equiv (τ.prod σ)) : Nonempty (ρ.Equiv σ) := by
  apply nonempty_equiv_of_card_intertwiningMap ρ σ
  intro B _ _ _ β
  let eHom : ((τ.prod ρ).IntertwiningMap β) ≃ ((τ.prod σ).IntertwiningMap β) :=
    { toFun := fun f => f.comp e.symm.toIntertwiningMap
      invFun := fun f => f.comp e.toIntertwiningMap
      left_inv := by
        intro f
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        exact congrArg f (e.symm_apply_apply x)
      right_inv := by
        intro f
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro x
        exact congrArg f (e.apply_symm_apply x) }
  have h := Nat.card_congr ((prodSourceIntertwiningEquiv τ ρ β).symm.trans
    (eHom.trans (prodSourceIntertwiningEquiv τ σ β)))
  rw [Nat.card_prod, Nat.card_prod] at h
  let : Finite (τ.IntertwiningMap β) :=
    Finite.of_injective (fun f : τ.IntertwiningMap β => (f : C → B)) DFunLike.coe_injective
  exact Nat.mul_left_cancel Nat.card_pos h

end Representation
