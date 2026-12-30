/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Changes
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Formula

/-!
# The universal obstruction cochain

Degenerate simplices lift and therefore have zero obstruction.
After pullback, equality of this cochain with the coboundary of a
specified change detects exactly when the changed map lifts simplexwise.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}}

theorem obstructionValue_degenerate (x : layer k Z _⦋k + 3⦌)
    (hx : x ∈ (layer k Z).degenerate (k + 3)) : obstructionValue x = 0 := by
  rw [(layer k Z).degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hx
  obtain ⟨i, t, rfl⟩ := hx
  refine (obstructionValue_zero_iff _).mpr ⟨(S Z).σ i (actual t), ?_⟩
  rw [SSet.σ_naturality_apply, include_actual]

/-- The normalized obstruction in the first omitted degree. -/
def cochain (k : ℕ) (Z : TopCat.{u}) : (coefficients k Z).normalizedCochains.X (k + 3) :=
  (coefficients k Z).normalizedOfValues obstructionValue obstructionValue_degenerate

theorem normalizedEval_cochain (x : layer k Z _⦋k + 3⦌) :
    (coefficients k Z).normalizedEval x (cochain k Z) = obstructionValue x :=
  (coefficients k Z).normalizedEval_ofValues _ _ x

variable {B : SSet.{u}} (b b' : B ⟶ layer k Z)
  (h : ∀ t : B _⦋k + 1⦌, b.app _ t = b'.app _ t)

theorem eval_obstruction_iff (x : B _⦋k + 3⦌) :
    ((coefficients k Z).pullback b).normalizedEval x
        (((coefficients k Z).restrictNormalized b).f _ (cochain k Z)) =
      ((coefficients k Z).pullback b).normalizedEval x
        (((coefficients k Z).pullback b).normalizedCochains.d _ (k + 3) (changes b b' h)) ↔
      ∃ u : S Z _⦋k + 3⦌, (includeSingular k Z).app _ u = b'.app _ x := by
  rw [LocalSystem.restrictNormalized, LocalSystem.normalizedEval_pull, normalizedEval_cochain,
    normalizedEval_d_changes]
  exact obstructionValue_iff (sameIntersections_of_agree b b' h x)

theorem cochain_iff :
    ((coefficients k Z).restrictNormalized b).f _ (cochain k Z) =
      ((coefficients k Z).pullback b).normalizedCochains.d _ (k + 3) (changes b b' h) ↔
      ∀ x : B _⦋k + 3⦌, ∃ u : S Z _⦋k + 3⦌,
        (includeSingular k Z).app _ u = b'.app _ x := by
  let M := (coefficients k Z).pullback b
  exact ⟨fun e x ↦ (eval_obstruction_iff b b' h x).mp (congrArg (M.normalizedEval x) e),
    fun e ↦ M.normalizedEval_ext fun x ↦ (eval_obstruction_iff b b' h x).mpr (e x)⟩

end EtaleHomotopy.Whitehead.Obstruction
