/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Equiv
import Mathlib.RepresentationTheory.Rep.Iso
import Nyll.JannsenWingberg.FiniteAlgebra.FiniteHomRecognition

/-! # Recognition of finite representations from intertwining-map counts -/

public section

namespace Representation

open scoped MonoidAlgebra

universe u v w

/-- Finite representations are equivalent if their intertwining-map counts into
every finite representation agree. -/
theorem nonempty_equiv_of_card_intertwiningMap {k : Type u} [CommRing k]
    {G : Type v} [Monoid G] {V W : Type w} [AddCommMonoid V] [Module k V] [Finite V]
    [AddCommMonoid W] [Module k W] [Finite W] (ρ : Representation k G V)
    (σ : Representation k G W)
    (h : ∀ (B : Type w) [AddCommMonoid B] [Module k B] [Finite B]
      (τ : Representation k G B), Nat.card (ρ.IntertwiningMap τ) =
        Nat.card (σ.IntertwiningMap τ)) : Nonempty (ρ.Equiv σ) := by
  let : Finite ρ.asModule := Finite.of_equiv V ρ.asModuleEquiv.toEquiv.symm
  let : Finite σ.asModule := Finite.of_equiv W σ.asModuleEquiv.toEquiv.symm
  have hcount : ∀ (B : Type w) [AddCommMonoid B] [Module k[G] B] [Finite B],
      Nat.card (ρ.asModule →ₗ[k[G]] B) = Nat.card (σ.asModule →ₗ[k[G]] B) := by
    intro B _ _ _
    let : AddCommGroup B := Module.addCommMonoidToAddCommGroup k[G]
    let B₀ := RestrictScalars k k[G] B
    let : Finite B₀ := Finite.of_equiv B (RestrictScalars.addEquiv k k[G] B).toEquiv.symm
    let τ : Representation k G B₀ := Representation.ofModule B
    let eB : τ.asModule ≃ₗ[k[G]] B := (Rep.counitIso (ModuleCat.of k[G] B)).toLinearEquiv
    have hρ := Nat.card_congr (IntertwiningMap.equivLinearMapAsModule ρ τ).toEquiv
    have hσ := Nat.card_congr (IntertwiningMap.equivLinearMapAsModule σ τ).toEquiv
    rw [← Nat.card_congr (LinearEquiv.arrowCongrAddEquiv
        (LinearEquiv.refl k[G] ρ.asModule) eB).toEquiv,
      ← Nat.card_congr (LinearEquiv.arrowCongrAddEquiv
        (LinearEquiv.refl k[G] σ.asModule) eB).toEquiv, ← hρ, ← hσ]
    exact h B₀ τ
  obtain ⟨e⟩ := ProCGroups.FiniteAlgebra.nonempty_linearEquiv_of_homCounts hcount
  let f := (IntertwiningMap.equivLinearMapAsModule ρ σ).symm e.toLinearMap
  exact ⟨f.ofBijective e.bijective⟩

/-- Maps from the regular representation and a scalar-character line are counted
by a vector and an eigenvector of the target representation. -/
theorem card_intertwiningMap_regular_prod_scalar {k : Type u} [CommRing k]
    {G : Type v} [Group G] {B : Type w} [AddCommMonoid B] [Module k B]
    (τ : Representation k G B) (line : Representation k G k) (χ : G → k)
    (hline : ∀ g a, (line g) a = χ g * a) :
    Nat.card (((leftRegular k G).prod line).IntertwiningMap τ) =
      Nat.card B * Nat.card {b : B // ∀ g, τ g b = χ g • b} := by
  let ρ := leftRegular k G
  let eProd : ((ρ.prod line).IntertwiningMap τ) ≃
      (ρ.IntertwiningMap τ) × (line.IntertwiningMap τ) :=
    { toFun := fun f => (f.comp (IntertwiningMap.inl k ρ line),
        f.comp (IntertwiningMap.inr k ρ line))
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
  let eLine : (line.IntertwiningMap τ) ≃ {b : B // ∀ g, τ g b = χ g • b} :=
    { toFun := fun f => ⟨f 1, fun g => by
        rw [← f.isIntertwining, hline, ← smul_eq_mul, map_smul]⟩
      invFun := fun b =>
        { toLinearMap := LinearMap.smulRight (LinearMap.id : k →ₗ[k] k) b.val
          isIntertwining' := fun g => LinearMap.ext fun a => by
            change (line g a) • b.val = τ g (a • b.val)
            rw [hline, map_smul, b.property g, smul_smul, mul_comm] }
      left_inv := by
        intro f
        apply IntertwiningMap.ext
        apply LinearMap.ext
        intro a
        change a • f 1 = f a
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := by
        intro b
        apply Subtype.ext
        exact one_smul k b.val }
  exact (Nat.card_congr (eProd.trans
    (_root_.Equiv.prodCongr (leftRegularMapEquiv τ).toEquiv eLine))).trans (Nat.card_prod _ _)

end Representation
