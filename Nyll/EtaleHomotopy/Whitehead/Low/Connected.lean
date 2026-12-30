/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Connectedness of the ordinary coskeleton

The unit of coskeleton is surjective on vertices, hence also on components.
This applies even when the cutoff is zero.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton

/-- Every component of a coskeleton contains the image of an original vertex. -/
theorem surjective_coskeleton_components (Z : SSet.{u}) (N : ℕ) :
    Function.Surjective (SSet.mapπ₀ ((unit N).app Z)) := by
  intro z
  obtain ⟨v, rfl⟩ := z.mk_surjective
  obtain ⟨w, rfl⟩ := ((isIso_iff_bijective _).mp (unit_app Z (Nat.zero_le N))).surjective v
  exact ⟨.mk w, rfl⟩

/-- Preconnectedness is preserved by every coskeleton. -/
theorem isPreconnected_coskeleton (Z : SSet.{u}) [Z.IsPreconnected] (N : ℕ) :
    ((SSet.cosk N).obj Z).IsPreconnected := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_coskeleton_components Z N a
  obtain ⟨y, rfl⟩ := surjective_coskeleton_components Z N b
  exact congrArg _ (Subsingleton.elim (α := SSet.π₀ Z) x y)

/-- Connectedness is preserved by every coskeleton. -/
theorem isConnected_coskeleton (Z : SSet.{u}) [Z.IsConnected] (N : ℕ) :
    ((SSet.cosk N).obj Z).IsConnected :=
  (isConnected_iff _).mpr ⟨isPreconnected_coskeleton Z N,
    ⟨((unit N).app Z).app _ (Classical.arbitrary (Z _⦋0⦌))⟩⟩

end EtaleHomotopy.Whitehead
