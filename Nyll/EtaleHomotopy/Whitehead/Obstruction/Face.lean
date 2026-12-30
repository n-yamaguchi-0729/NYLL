/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Simplex
public import Nyll.EtaleHomotopy.Whitehead.Low.KanCoskeleton

/-!
# The singular faces retained by a coskeleton

The last retained dimension is written as k + 2. We use the inverse
of the unit in this dimension to regard each face as a genuine singular
simplex. Agreement on the next lower skeleton is tested by faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Coskeleton Singular

/-- A coskeleton retaining at least the triangles. -/
abbrev layer (k : ℕ) (Z : TopCat.{u}) : SSet.{u} := (SSet.cosk (k + 2)).obj (S Z)

/-- The canonical map from the singular complex. -/
abbrev includeSingular (k : ℕ) (Z : TopCat.{u}) : S Z ⟶ layer k Z :=
  (unit (k + 2)).app (S Z)

variable {k : ℕ} {Z : TopCat.{u}}

/-- Recover the singular simplex in the last retained dimension. -/
def actual (x : layer k Z _⦋k + 2⦌) : S Z _⦋k + 2⦌ :=
  ((isIso_iff_bijective _).mp (unit_app (S Z) (le_refl (k + 2)))).surjective x |>.choose

theorem include_actual (x : layer k Z _⦋k + 2⦌) : (includeSingular k Z).app _ (actual x) = x :=
  ((isIso_iff_bijective _).mp (unit_app (S Z) (le_refl (k + 2)))).surjective x |>.choose_spec

theorem actual_include (x : S Z _⦋k + 2⦌) : actual ((includeSingular k Z).app _ x) = x :=
  ((isIso_iff_bijective _).mp (unit_app (S Z) (le_refl (k + 2)))).injective
    (include_actual _)

/-- A pair of last-dimensional simplices with the same boundary. -/
def SameBoundary (x y : layer k Z _⦋k + 2⦌) : Prop :=
  ∀ j, (layer k Z).δ j x = (layer k Z).δ j y

theorem SameBoundary.matching {x y : layer k Z _⦋k + 2⦌} (h : SameBoundary x y) :
    Matching (actual x) (actual y) := by
  intro j
  apply ((isIso_iff_bijective _).mp (unit_app (S Z) (Nat.le_succ (k + 1)))).injective
  erw [SSet.δ_naturality_apply (includeSingular k Z),
    SSet.δ_naturality_apply (includeSingular k Z), include_actual, include_actual]
  exact h j

/-- Equality one degree below the retained faces of two given boundaries. -/
def SameIntersections (x y : layer k Z _⦋k + 3⦌) : Prop :=
  ∀ i, SameBoundary ((layer k Z).δ i x) ((layer k Z).δ i y)

theorem sameIntersections_refl (x : layer k Z _⦋k + 3⦌) : SameIntersections x x :=
  fun _ _ ↦ rfl

theorem sameBoundary_of_horn {X : SSet.{u}} {a b : X _⦋k + 3⦌} (i : Fin (k + 4))
    (h : ∀ j, j ≠ i → ∀ l, X.δ l (X.δ j a) = X.δ l (X.δ j b)) (l : Fin (k + 3)) :
    X.δ l (X.δ i a) = X.δ l (X.δ i b) := by
  rcases lt_or_ge l.castSucc i with e | e
  · rw [SSet.δ_comp_δ'_apply e, SSet.δ_comp_δ'_apply e]
    exact h _ e.ne _
  · have h' : i < l.succ := lt_of_le_of_lt e Fin.castSucc_lt_succ
    rw [← SSet.δ_comp_δ''_apply e, ← SSet.δ_comp_δ''_apply e]
    exact h _ h'.ne' _

end EtaleHomotopy.Whitehead.Obstruction
