/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Cartesian coverings of simplicial sets

A covering is a natural transformation whose naturality squares are
pullbacks. Thus a lift of any restriction of a simplex determines a
unique lift of that simplex. In particular it suffices to prescribe
the lift at one vertex.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A simplicial covering, expressed by cartesian naturality squares. -/
def CartesianCover {A B : SSet.{u}} (p : A ⟶ B) : Prop :=
  ∀ ⦃i j⦄ (a : i ⟶ j), IsPullback (A.map a) (p.app i) (p.app j) (B.map a)

namespace CartesianCover

variable {A B : SSet.{u}} {p : A ⟶ B} (hp : CartesianCover p)
  {i j : SimplexCategoryᵒᵖ}

include hp

/-- A lift of any restriction extends to a lift of the entire simplex. -/
theorem exists_lift (a : i ⟶ j) (x : B.obj i) (y : A.obj j)
    (h : p.app j y = B.map a x) :
    ∃ z : A.obj i, A.map a z = y ∧ p.app i z = x :=
  Types.exists_of_isPullback (hp a) y x h

/-- A simplex is determined by its image and any one of its restrictions. -/
theorem ext (a : i ⟶ j) {x y : A.obj i}
    (h : p.app i x = p.app i y) (e : A.map a x = A.map a y) : x = y :=
  Types.ext_of_isPullback (hp a) e h

/-- Unique lifting from an arbitrary vertex. -/
theorem exists_unique {n : ℕ} (i : Fin (n + 1)) (x : B _⦋n⦌) (y : A _⦋0⦌)
    (h : p.app _ y = B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x) :
    ∃! z : A _⦋n⦌, A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z = y ∧ p.app _ z = x := by
  let a := (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op
  obtain ⟨z, hz, ez⟩ := hp.exists_lift a x y h
  exact ⟨z, ⟨hz, ez⟩, fun _ hw ↦ hp.ext a (hw.2.trans ez.symm) (hw.1.trans hz.symm)⟩

end CartesianCover

end EtaleHomotopy
