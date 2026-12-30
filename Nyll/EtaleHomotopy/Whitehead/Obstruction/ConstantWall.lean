/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.EdgeCylinder
public import Nyll.EtaleHomotopy.Whitehead.SidePointed

/-!
# The side map for two maps agreeing on the subspace

A constant homotopy on the subspace gives the prescribed wall. A
change of frame upstairs, trivial on that wall, makes the associated
cocycle extend over the whole cylinder.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Whitehead

open RelativeCylinder

variable {A B K : PointedSSet.{u}} {i : A ⟶ B} {u v : B ⟶ K}

/-- The constant homotopy on the common restriction. -/
def fixedHomotopy (e : i ≫ u = i ≫ v) : PointedSSet.Homotopy (i ≫ u) (i ≫ v) where
  hom :=
    { h := fst A.right Δ[1] ≫ (i ≫ u).right
      h₀ := SSet.ι₀_fst_assoc _ _
      h₁ := (SSet.ι₁_fst_assoc _ _).trans (congrArg (Under.forget _).map e)
      rel := by
        refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact False.elim x.1.property }
  marked := by rw [whiskerRight_fst_assoc, Under.w]

variable [Mono i.right] (e : i ≫ u = i ≫ v)

/-- Side data for a homotopy with stationary restriction. -/
def fixedSide : (side i.right).toSSet ⟶ K.right :=
  desc i.right u.right v.right (fixedHomotopy e).hom.h
    (fixedHomotopy e).hom.h₀ (fixedHomotopy e).hom.h₁

variable {A' B' : PointedSSet.{u}} {i' : A' ⟶ B'} {a : A' ⟶ A} {b : B' ⟶ B}
  (s : CommSq a.right i'.right i.right b.right)
  {G : Type v} [Group G] (c : EdgeCocycle G K.right)

theorem exists_fixedSide_cocycle (p : B'.right _⦋0⦌ → G)
    (hp : (c.pullback (b.right ≫ u.right)).Intertwines
      (c.pullback (b.right ≫ v.right)) p)
    (hi : p ∘ i'.right.app _ = 1) :
    ∃ w : EdgeCocycle G (B'.right ⊗ Δ[1]),
      w.pullback (side i'.right).ι = c.pullback (mapSide s ≫ fixedSide e) := by
  obtain ⟨w, h₀, h₁, hw⟩ := EdgeCocycle.exists_cylinder i'.right _ _ p hp hi
  refine ⟨w, EdgeCocycle.side_ext _ ?_ ?_ ?_⟩
  · rw [← EdgeCocycle.pullback_comp, wall_ι, hw, ← EdgeCocycle.pullback_comp,
      ← EdgeCocycle.pullback_comp, ← EdgeCocycle.pullback_comp, wall_mapSide_assoc,
      fixedSide, wall_desc]
    change c.pullback (fst A'.right Δ[1] ≫ i'.right ≫ b.right ≫ u.right) =
      c.pullback (a.right ▷ Δ[1] ≫ fst A.right Δ[1] ≫ i.right ≫ u.right)
    rw [whiskerRight_fst_assoc, s.w_assoc]
  · rw [← EdgeCocycle.pullback_comp, side₀_ι, h₀, ← EdgeCocycle.pullback_comp,
      side₀_mapSide_assoc, fixedSide, side₀_desc]
  · rw [← EdgeCocycle.pullback_comp, side₁_ι, h₁, ← EdgeCocycle.pullback_comp,
      side₁_mapSide_assoc, fixedSide, side₁_desc]

end EtaleHomotopy.Whitehead
