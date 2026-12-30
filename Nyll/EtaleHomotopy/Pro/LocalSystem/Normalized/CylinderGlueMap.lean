/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderGlue

/-!
# Extension from the three faces after refinement

The glued map restricts under a map of pairs to the map glued from the
three restrictions. Consequently a single extension equation prescribes
the value on the wall and on each of the ends.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeCylinder

variable {A X A' X' Y : SSet.{u}} {i : A ⟶ X} [Mono i]
  {i' : A' ⟶ X'} {a : A' ⟶ A} {b : X' ⟶ X} (s : CommSq a i' i b)
  (u v : X ⟶ Y) (H : A ⊗ Δ[1] ⟶ Y)
  (h₀ : SSet.ι₀ ≫ H = i ≫ u) (h₁ : SSet.ι₁ ≫ H = i ≫ v)

theorem mapSide_desc [Mono i'] :
    mapSide s ≫ desc i u v H h₀ h₁ =
      desc i' (b ≫ u) (b ≫ v) (a ▷ Δ[1] ≫ H)
        (by rw [SSet.ι₀_comp_assoc, h₀, ← Category.assoc, s.w, Category.assoc])
        (by rw [SSet.ι₁_comp_assoc, h₁, ← Category.assoc, s.w, Category.assoc]) := by
  apply side_ext i'
  · rw [wall_mapSide_assoc, wall_desc, wall_desc]
  · rw [side₀_mapSide_assoc, side₀_desc, side₀_desc]
  · rw [side₁_mapSide_assoc, side₁_desc, side₁_desc]

/-- A map extending the refined side has precisely the prescribed three restrictions. -/
theorem extend_mapSide_iff (G : X' ⊗ Δ[1] ⟶ Y) :
    (side i').ι ≫ G = mapSide s ≫ desc i u v H h₀ h₁ ↔
      i' ▷ Δ[1] ≫ G = a ▷ Δ[1] ≫ H ∧
      SSet.ι₀ ≫ G = b ≫ u ∧ SSet.ι₁ ≫ G = b ≫ v := by
  constructor
  · intro e
    have hw := congrArg (wall i' ≫ ·) e
    have hs := congrArg (side₀ i' ≫ ·) e
    have ht := congrArg (side₁ i' ≫ ·) e
    rw [wall_ι_assoc, wall_mapSide_assoc, wall_desc] at hw
    rw [side₀_ι_assoc, side₀_mapSide_assoc, side₀_desc] at hs
    rw [side₁_ι_assoc, side₁_mapSide_assoc, side₁_desc] at ht
    exact ⟨hw, hs, ht⟩
  · rintro ⟨hw, hs, ht⟩
    apply side_ext i'
    · rw [wall_ι_assoc, wall_mapSide_assoc, wall_desc, hw]
    · rw [side₀_ι_assoc, side₀_mapSide_assoc, side₀_desc, hs]
    · rw [side₁_ι_assoc, side₁_mapSide_assoc, side₁_desc, ht]

end EtaleHomotopy.RelativeCylinder
