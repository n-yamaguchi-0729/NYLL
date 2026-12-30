/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.FiniteRepresentationRecognition
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Equiv
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Finite Hom counts for an arbitrary regular multiplicity -/

public section

namespace Representation

private theorem card_intertwiningMap_prod_factors
    {k G W B : Type*} [CommRing k] [Group G]
    [AddCommMonoid W] [Module k W] [AddCommMonoid B] [Module k B]
    (ρ : Representation k G W) (τ : Representation k G B) (line : Representation k G k) :
    Nat.card ((ρ.prod line).IntertwiningMap τ) =
      Nat.card (ρ.IntertwiningMap τ) * Nat.card (line.IntertwiningMap τ) := by
  let e : ((ρ.prod line).IntertwiningMap τ) ≃
      (ρ.IntertwiningMap τ) × (line.IntertwiningMap τ) :=
    { toFun := fun f =>
        (f.comp (IntertwiningMap.inl k ρ line), f.comp (IntertwiningMap.inr k ρ line))
      invFun := fun f => f.1.comp (IntertwiningMap.fst k ρ line) +
        f.2.comp (IntertwiningMap.snd k ρ line)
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
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- Maps from `n` regular copies and a scalar line are counted by `n` arbitrary
vectors and one scalar eigenvector. This uses no semisimplicity assumption. -/
theorem card_intertwiningMap_free_prod_scalar
    {k G B : Type*} [CommRing k] [Group G]
    [AddCommMonoid B] [Module k B] [Finite B]
    (n : ℕ) (τ : Representation k G B) (line : Representation k G k)
    (χ : G → k) (hline : ∀ g a, (line g) a = χ g * a) :
    Nat.card (((free k G (Fin n)).prod line).IntertwiningMap τ) =
      Nat.card B ^ n * Nat.card {b : B // ∀ g, τ g b = χ g • b} := by
  have hLine : Nat.card (line.IntertwiningMap τ) =
      Nat.card {b : B // ∀ g, τ g b = χ g • b} := by
    have h := card_intertwiningMap_regular_prod_scalar τ line χ hline
    rw [card_intertwiningMap_prod_factors (leftRegular k G) τ line,
      Nat.card_congr (leftRegularMapEquiv τ).toEquiv] at h
    exact Nat.mul_left_cancel (Nat.card_pos : 0 < Nat.card B) h
  rw [card_intertwiningMap_prod_factors (free k G (Fin n)) τ line,
    Nat.card_congr (freeLiftLEquiv τ (Fin n)).toEquiv, hLine, Nat.card_fun, Nat.card_fin]

end Representation
