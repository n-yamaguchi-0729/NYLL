/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Evaluation

/-!
# Restriction of normalized cochains

A simplicial monomorphism reflects degeneracy. Thus extension by zero
gives a section of restriction in every degree, even for nonconstant
local coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) {n : ℕ}

/-- The restriction of normalized cochains along a simplicial map. -/
def restrictNormalized :
    L.normalizedCochains ⟶ (L.pullback i).normalizedCochains :=
  normalizedCochainsMap (L.pull i)

theorem restrictNormalized_eq_zero_iff (v : L.normalizedCochains.X n) :
    (L.restrictNormalized i).f n v = 0 ↔
      ∀ x : A _⦋n⦌, L.normalizedEval (i.app _ x) v = 0 := by
  constructor
  · intro h x
    exact (L.normalizedEval_pull i v x).symm.trans
      ((congrArg ((L.pullback i).normalizedEval x) h).trans (map_zero _))
  · intro h
    exact (L.pullback i).normalizedEval_ext fun x ↦
      (L.normalizedEval_pull i v x).trans ((h x).trans (map_zero _).symm)

/-- Value on a chosen preimage of a simplex, or zero outside the image. -/
def normalizedExtensionValue (v : (L.pullback i).normalizedCochains.X n)
    (x : X _⦋n⦌) : L.fiber x := by
  classical
  exact if h : ∃ a, i.app _ a = x then
    h.choose_spec ▸ ((L.pullback i).normalizedEval h.choose v : L.fiber (i.app _ h.choose))
  else 0

variable [Mono i]

theorem normalizedExtensionValue_app (v : (L.pullback i).normalizedCochains.X n) (a : A _⦋n⦌) :
    L.normalizedExtensionValue i v (i.app _ a) = (L.pullback i).normalizedEval a v := by
  have h : ∃ b, i.app _ b = i.app _ a := ⟨a, rfl⟩
  have hi : Function.Injective (i.app (op ⦋n⦌)) := (mono_iff_injective _).mp inferInstance
  have e : ∀ b (p : i.app _ b = i.app _ a),
      (p ▸ ((L.pullback i).normalizedEval b v : L.fiber (i.app _ b)) : L.fiber (i.app _ a)) =
        (L.pullback i).normalizedEval a v := by
    intro b p
    obtain rfl := hi p
    rfl
  unfold normalizedExtensionValue
  erw [dite_eq_left h]
  exact e _ _

/-- Extension by zero off a simplicial monomorphism, defined in each degree. -/
def extendNormalizedByZero (v : (L.pullback i).normalizedCochains.X n) :
    L.normalizedCochains.X n := by
  refine L.normalizedOfValues (L.normalizedExtensionValue i v) ?_
  intro x hx
  by_cases h : ∃ a, i.app _ a = x
  · obtain ⟨a, rfl⟩ := h
    exact (L.normalizedExtensionValue_app i v a).trans
      ((L.pullback i).normalizedEval_degenerate v a ((SSet.degenerate_iff_of_mono i a).mp hx))
  · exact dite_eq_right h

theorem restrictNormalized_extendByZero (v : (L.pullback i).normalizedCochains.X n) :
    (L.restrictNormalized i).f n (L.extendNormalizedByZero i v) = v := by
  apply (L.pullback i).normalizedEval_ext
  intro x
  refine (L.normalizedEval_pull i _ x).trans ?_
  rw [extendNormalizedByZero, normalizedEval_ofValues]
  exact L.normalizedExtensionValue_app i v x

theorem restrictNormalized_surjective (n : ℕ) :
    Function.Surjective ((L.restrictNormalized i).f n) :=
  fun v ↦ ⟨L.extendNormalizedByZero i v, L.restrictNormalized_extendByZero i v⟩

end EtaleHomotopy.LocalSystem
