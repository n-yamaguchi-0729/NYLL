/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Chains eventually lying in a subcomplex

Suppose an endomorphism of a chain complex restricts to one of a
subcomplex. The chains carried into the subcomplex by some iterate
form a subgroup, even when the number of iterations depends on the chain.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Preadditive HomologicalComplex

universe v s

namespace EtaleHomotopy.Subdivision

variable {C : Type s} [Category.{v} C] [Preadditive C] {K L : ChainComplex C ℕ}
  (i : L ⟶ K) (σ : K ⟶ K) (τ : L ⟶ L)

/-- Iterate a chain endomorphism. -/
def power (k : ℕ) : K ⟶ K := (End.of σ ^ k).asHom

/-- Iterating zero times is the identity. -/
theorem power_zero : power σ 0 = 𝟙 K := by rw [power, pow_zero, End.one_asHom]

/-- Perform one iteration, then the remaining iterations. -/
theorem power_succ (k : ℕ) : power σ (k + 1) = σ ≫ power σ k := by
  rw [power, pow_succ, End.mul_asHom]
  rfl

/-- Split an iteration into two consecutive parts. -/
theorem power_add (k l : ℕ) : power σ (k + l) = power σ k ≫ power σ l := by
  rw [power, Nat.add_comm, pow_add, End.mul_asHom]
  rfl

/-- A morphism commuting with two endomorphisms commutes with their iterates. -/
theorem power_comm (hi : τ ≫ i = i ≫ σ) (k : ℕ) : power τ k ≫ i = i ≫ power σ k := by
  induction k with
  | zero => rw [power_zero, power_zero, Category.comp_id, Category.id_comp]
  | succ k ih =>
    rw [power_succ, power_succ, Category.assoc, ih, ← Category.assoc, hi, Category.assoc]

/-- Iteration of an endomorphism homotopic to the identity acts trivially on homology. -/
theorem homologyMap_power [CategoryWithHomology C] (h : Homotopy (𝟙 K) σ) (k n : ℕ) :
    homologyMap (power σ k) n = 𝟙 _ := by
  induction k with
  | zero => rw [power_zero, homologyMap_id]
  | succ k ih =>
    rw [power_succ, homologyMap_comp, ih, Category.comp_id, ← h.homologyMap_eq, homologyMap_id]

variable (hi : τ ≫ i = i ≫ σ) (R : C) (n : ℕ)

include hi in
private theorem iterate_factor {k : ℕ} {x : R ⟶ K.X n} {y : R ⟶ L.X n}
    (h : y ≫ i.f n = x ≫ (power σ k).f n) (l : ℕ) :
    (y ≫ (power τ l).f n) ≫ i.f n = x ≫ (power σ (k + l)).f n := by
  rw [Category.assoc, ← comp_f, power_comm i σ τ hi, comp_f, ← Category.assoc, h,
    Category.assoc, power_add, comp_f]

/-- The subgroup of chains that are in the image of `i` after some number
of iterations of `σ`. -/
def eventualImage : AddSubgroup (R ⟶ K.X n) where
  carrier := { x | ∃ k : ℕ, ∃ y : R ⟶ L.X n, y ≫ i.f n = x ≫ (power σ k).f n }
  zero_mem' := ⟨0, 0, by rw [zero_comp, zero_comp]⟩
  add_mem' := by
    rintro x y ⟨k, x', hx⟩ ⟨l, y', hy⟩
    refine ⟨k + l, x' ≫ (power τ l).f n + y' ≫ (power τ k).f n, ?_⟩
    rw [add_comp, add_comp, iterate_factor i σ τ hi R n hx,
      iterate_factor i σ τ hi R n hy, Nat.add_comm l k]
  neg_mem' := by
    rintro x ⟨k, x', hx⟩
    exact ⟨k, -x', by rw [neg_comp, neg_comp, hx]⟩

end EtaleHomotopy.Subdivision
