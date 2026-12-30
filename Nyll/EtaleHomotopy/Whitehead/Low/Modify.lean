/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.ModifySkeleton
public import Nyll.EtaleHomotopy.Whitehead.AdjunctionCoskeleton
public import Nyll.EtaleHomotopy.Whitehead.RelativeSkeleton

/-!
# Changing a map to a coskeleton in the cutoff dimension

First attach the prescribed simplices, preserving the preceding skeleton.
The coskeleton adjunction then extends the modified map to the whole domain.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton

variable {A B Z : SSet.{u}} {k : ℕ}

/-- Change a map to a coskeleton in degree k+2, relative to a given
source, without changing any faces or degeneracies. -/
theorem modify_coskeleton (i : A ⟶ B) (f : B ⟶ (SSet.cosk (k + 2)).obj Z)
    (y : B _⦋k + 2⦌ → (SSet.cosk (k + 2)).obj Z _⦋k + 2⦌)
    (hy : ∀ x j, ((SSet.cosk (k + 2)).obj Z).δ j (y x) =
      ((SSet.cosk (k + 2)).obj Z).δ j (f.app _ x))
    (hd : ∀ x ∈ B.degenerate (k + 2), y x = f.app _ x)
    (hi : ∀ a, y (i.app _ a) = f.app _ (i.app _ a)) :
    ∃ g : B ⟶ (SSet.cosk (k + 2)).obj Z, i ≫ g = i ≫ f ∧
      (∀ x, g.app _ x = y x) ∧
      (∀ x : B _⦋k + 1⦌, g.app _ x = f.app _ x) := by
  obtain ⟨h, e, hh⟩ := modify_relative_skeleton (d := k + 1) i f y hy hd hi
  have := truncation_skeleton i (k + 2)
  let g := extend (k + 2) (skeletonOfMono i (k + 3)).ι h
  have hg : (skeletonOfMono i (k + 3)).ι ≫ g = h := comp_extend _ _ _
  have hg' : (skeletonOfMono i (k + 2)).ι ≫ g = (skeletonOfMono i (k + 2)).ι ≫ f := by
    change (r i (k + 2) ≫ (skeletonOfMono i (k + 3)).ι) ≫ g = _
    rw [Category.assoc, hg, e]
  refine ⟨g, ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact ((intoSkeleton_ι_assoc i (k + 2) g).symm.trans
      (congrArg (intoSkeleton i (k + 2) ≫ ·) hg')).trans (intoSkeleton_ι_assoc i (k + 2) f)
  · exact (congrArg (fun a : (skeletonOfMono i (k + 3) : SSet) ⟶ (SSet.cosk (k + 2)).obj Z ↦
      a.app _ (skeletonSimplex i x)) hg).trans (hh x)
  · exact congrArg (fun a : (skeletonOfMono i (k + 2) : SSet) ⟶ (SSet.cosk (k + 2)).obj Z ↦
      a.app _ (skeletonSimplex i x)) hg'

end EtaleHomotopy.Whitehead
