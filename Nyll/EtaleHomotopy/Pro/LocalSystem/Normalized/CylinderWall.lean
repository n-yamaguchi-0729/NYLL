/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderRestriction
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderFaces

/-!
# Restrictions of normalized cochains to the faces of a relative cylinder

The restriction to the side vanishes precisely when all three face
restrictions vanish. Pulling back to either intersection can be done
in either order.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

open RelativeCylinder

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) {n : ℕ}

theorem restrictNormalized_side_eq_zero_iff
    (v : (L.pullback (fst X Δ[1])).normalizedCochains.X n) :
    ((L.pullback (fst X Δ[1])).restrictNormalized (side i).ι).f n v = 0 ↔
      ((L.pullback (fst X Δ[1])).restrictNormalized (i ▷ Δ[1])).f n v = 0 ∧
      ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n v = 0 ∧
      ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n v = 0 := by
  simp only [restrictNormalized_eq_zero_iff]
  constructor
  · intro h
    exact ⟨fun z ↦ h ((wall i).app _ z), fun x ↦ h ((side₀ i).app _ x),
      fun x ↦ h ((side₁ i).app _ x)⟩
  · rintro ⟨h, h₀, h₁⟩ x
    rcases side_cases i x with ⟨z, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact h z
    · exact h₀ y
    · exact h₁ y

theorem restrictNormalized_wall_ι₀
    (v : (L.pullback (fst X Δ[1])).normalizedCochains.X n) :
    (L.restrictNormalized i).f n
        (((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n v) =
      (((L.pullback (fst X Δ[1])).pullback (i ▷ Δ[1])).restrictNormalized SSet.ι₀).f n
        (((L.pullback (fst X Δ[1])).restrictNormalized (i ▷ Δ[1])).f n v) := by
  let M := L.pullback (fst X Δ[1])
  have s : CommSq SSet.ι₀ i (i ▷ Δ[1]) SSet.ι₀ := ⟨rfl⟩
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.f n) (M.restrictNormalized_square s)) v

theorem restrictNormalized_wall_ι₁
    (v : (L.pullback (fst X Δ[1])).normalizedCochains.X n) :
    (L.restrictNormalized i).f n
        (((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n v) =
      (((L.pullback (fst X Δ[1])).pullback (i ▷ Δ[1])).restrictNormalized SSet.ι₁).f n
        (((L.pullback (fst X Δ[1])).restrictNormalized (i ▷ Δ[1])).f n v) := by
  let M := L.pullback (fst X Δ[1])
  have s : CommSq SSet.ι₁ i (i ▷ Δ[1]) SSet.ι₁ := ⟨rfl⟩
  exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.f n) (M.restrictNormalized_square s)) v

end EtaleHomotopy.LocalSystem
