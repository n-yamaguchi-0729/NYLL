/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Detect
public import Nyll.ModuliOfCurves.Infinitesimal.FixedPoint
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Zeros forced by disjoint marked sections

A nontrivial vertical endomorphism fixing the base changes of `n`
distinct rational sections gives a nonzero derivation with at least
`n` distinct closed zeros.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal.Vertical

open CategoryTheory AlgebraicGeometry Stacks.Curves

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {X Z : Scheme.{u}}
  {π : Z ⟶ X} {b : Z ⟶ Spec (dual (.of k))} {p : X ⟶ Spec (.of k)}
  [LocallyOfFiniteType p] {n : ℕ}

theorem exists_derivation_with_zeros (σ : Vertical b) (sq : IsPullback π b p (dualNumberToBase k))
    (hne : σ.hom ≠ 𝟙 Z) (s : Fin n → (Spec (.of k) ⟶ X))
    (hs : ∀ i, s i ≫ p = 𝟙 _) (hi : Function.Injective s)
    (hfixed : ∀ i, ∃ τ : Spec (dual (.of k)) ⟶ Z, τ ≫ b = 𝟙 _ ∧
      τ ≫ π = dualNumberToBase k ≫ s i ∧ τ ≫ σ.hom = τ) :
    ∃ D : SheafDerivationOf p, D ≠ 0 ∧ ∃ t : Fin n → X, Function.Injective t ∧
      ∀ i, ∃ hx : IsClosed ({t i} : Set X), D.Fixes (t i) hx := by
  let x := IsLocalRing.closedPoint k
  refine ⟨(σ.field sq).derivation, fun hz => hne (σ.eq_id_of_zero sq hz),
    fun i => s i x, fun i j h => hi (ext_of_apply_closedPoint_eq p (hs i) (hs j) h), ?_⟩
  intro i
  have hx : IsClosed ({s i x} : Set X) := (pointEquivClosedPoint p ⟨s i, hs i⟩).property
  obtain ⟨τ, hτ, hp, he⟩ := hfixed i
  exact ⟨hx, (σ.field sq).fixes (s i) x hx (σ.field_fixed sq _ (hs i) τ hτ hp he)⟩

end Nyll.ModuliOfCurves.Infinitesimal.Vertical
