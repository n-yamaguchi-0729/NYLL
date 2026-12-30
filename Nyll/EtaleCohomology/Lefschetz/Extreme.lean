/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.Components
public import Nyll.EtaleCohomology.Lefschetz.SmoothHyperplane

/-!
# The extreme Lefschetz maps

The top power is an isomorphism without any connectedness hypothesis,
including the empty scheme. Together with the zeroth power this settles
every exponent in dimensions zero and one.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace EtaleCohomology

open Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} (n : ℕ) (p : X ⟶ Spec (.of k))
    [IsProper p] [SmoothOfRelativeDimension n p] {L : X.Modules} (hL : IsInvertible L)

/-- Hard Lefschetz from degree zero to degree twice the dimension. -/
theorem hardLefschetz_top (ha : @IsAmple X L hL.stacksLine) :
    let _ : Smooth p := SmoothOfRelativeDimension.smooth n p
    Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hℓ hL) n n le_rfl) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  apply bijective_lefschetzMap_of_integral p hℓ hL n n le_rfl ha
  intro Y _ q _ _ M hM hA
  exact bijective_lefschetzMap_top_of_isAmple hℓ n q hM hA

/-- All Lefschetz isomorphisms for smooth proper schemes of pure
dimension at most one, over an arbitrary algebraically closed field. -/
theorem hardLefschetz_of_dim_le_one (ha : @IsAmple X L hL.stacksLine) (hn : n ≤ 1)
    (i : ℕ) (hi : i ≤ n) :
    let _ : Smooth p := SmoothOfRelativeDimension.smooth n p
    Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hℓ hL) n i hi) := by
  rcases (show i = 0 ∨ i = n by omega) with rfl | rfl
  · exact bijective_lefschetzMap_zero _ n
  · exact hardLefschetz_top hℓ _ p hL ha

end EtaleCohomology
