/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderPair

/-!
# Cylinder maps for a commutative square

A map of pairs carries the smaller and the larger cylinder subcomplexes
into their counterparts, yielding two new maps of pairs.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeCylinder

variable {A X A' X' : SSet.{u}} {i : A ⟶ X} {i' : A' ⟶ X'}
  {a : A' ⟶ A} {b : X' ⟶ X} (s : CommSq a i' i b)

/-- Restrict the cylinder map to the side and initial end. -/
def mapNear : (near i').toSSet ⟶ (near i).toSSet :=
  SSet.Subcomplex.lift ((near i').ι ≫ b ▷ Δ[1]) (by
    rintro m _ ⟨⟨x, hx⟩, rfl⟩
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · refine Or.inl ⟨(a ▷ Δ[1]).app _ y, Prod.ext ?_ rfl⟩
      exact congrArg (fun k : A' ⟶ X ↦ k.app m y.1) s.w
    · exact Or.inr ⟨b.app _ y, rfl⟩)

/-- Restrict the cylinder map to the side and both ends. -/
def mapSide : (side i').toSSet ⟶ (side i).toSSet :=
  SSet.Subcomplex.lift ((side i').ι ≫ b ▷ Δ[1]) (by
    rintro m _ ⟨⟨x, hx⟩, rfl⟩
    rcases hx with hx | ⟨y, rfl⟩
    · exact Or.inl ((mapNear s).app m ⟨x, hx⟩).property
    · exact Or.inr ⟨b.app _ y, rfl⟩)

theorem nearSquare : CommSq (mapNear s) (near i').ι (near i).ι (b ▷ Δ[1]) := ⟨rfl⟩

theorem sideSquare : CommSq (mapSide s) (side i').ι (side i).ι (b ▷ Δ[1]) := ⟨rfl⟩

end EtaleHomotopy.RelativeCylinder
