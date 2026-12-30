/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Gluing
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Global

/-!
# One step of relative skeletal lifting

The relative skeletal pushout solves all cells of a given dimension
simultaneously. Extend their homotopies to the entire target, keeping
the old skeleton fixed. This gives a strict square for the next step.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CellLift

variable {P Q E F : TopCat.{u}} {p : P ⟶ Q} {w : E ⟶ F} {α : P ⟶ E} {β : Q ⟶ F}
  {n : ℕ} {A B : SSet.{u}}

/-- Restrict a relative homotopy to a smaller prescribed subspace. -/
theorem restrict {X Y : TopCat.{u}} {f g : X ⟶ Y} {U V : Set X}
    (H : f.hom.HomotopicRel g.hom U) (h : V ⊆ U) : f.hom.HomotopicRel g.hom V := by
  obtain ⟨K⟩ := H
  exact ⟨⟨K.toHomotopy, fun t _ hx ↦ K.eq_fst t (h hx)⟩⟩

/-- Attaching cells and extending the target homotopy, relative to
the entire old skeleton. -/
theorem CanLift.step_relative (H : CanLift n p w α β) (hw : p ≫ β = α ≫ w)
    (i : A ⟶ B) (a : |(skeletonOfMono i n : SSet)| ⟶ P) (b : |B| ⟶ Q)
    (h : SSet.toTop.map (skeletonOfMono i n).ι ≫ b = a ≫ p) :
    ∃ (c : |(skeletonOfMono i (n + 1) : SSet)| ⟶ E) (d : |B| ⟶ F),
      SSet.toTop.map (relativeCellComplexOfMono.r i n) ≫ c = a ≫ α ∧
      SSet.toTop.map (skeletonOfMono i (n + 1)).ι ≫ d = c ≫ w ∧
      d.hom.HomotopicRel (b ≫ β).hom (Set.range (SSet.toTop.map (skeletonOfMono i n).ι)) := by
  have e : SSet.toTop.map (relativeCellComplexOfMono.r i n) ≫
      SSet.toTop.map (skeletonOfMono i (n + 1)).ι = SSet.toTop.map (skeletonOfMono i n).ι := by
    rw [← SSet.toTop.map_comp, relativeCellComplexOfMono.r, Subcomplex.homOfLE_ι]
  obtain ⟨c, d, hc, hd, G⟩ := (H.attach hw i).global (skeletonOfMono i (n + 1)).ι a b
    (by rw [← Category.assoc, e, h])
  rw [e] at G
  exact ⟨c, d, hc, hd, G⟩

/-- One step of lifting relative to the source of a simplicial inclusion. -/
theorem CanLift.step (H : CanLift n p w α β) (hw : p ≫ β = α ≫ w)
    (i : A ⟶ B) (a : |(skeletonOfMono i n : SSet)| ⟶ P) (b : |B| ⟶ Q)
    (h : SSet.toTop.map (skeletonOfMono i n).ι ≫ b = a ≫ p) :
    ∃ (c : |(skeletonOfMono i (n + 1) : SSet)| ⟶ E) (d : |B| ⟶ F),
      SSet.toTop.map (relativeCellComplexOfMono.r i n) ≫ c = a ≫ α ∧
      SSet.toTop.map (skeletonOfMono i (n + 1)).ι ≫ d = c ≫ w ∧
      d.hom.HomotopicRel (b ≫ β).hom (Set.range (SSet.toTop.map i)) := by
  obtain ⟨c, d, hc, hd, G⟩ := H.step_relative hw i a b h
  refine ⟨c, d, hc, hd, restrict G ?_⟩
  have hi : Subcomplex.range i ≤ skeletonOfMono i n := le_sup_left
  have e : SSet.toTop.map (Subcomplex.lift i hi) ≫ SSet.toTop.map (skeletonOfMono i n).ι =
      SSet.toTop.map i := by
    rw [← SSet.toTop.map_comp, Subcomplex.lift_ι]
  rintro _ ⟨x, rfl⟩
  exact ⟨_, ConcreteCategory.congr_hom e x⟩

end EtaleHomotopy.CellLift
