/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Coherent choices on a cofiltered system

When all the transition maps are bijections, a single choice at a single
object extends uniquely to compatible choices at every object. The proof
uses common refinements of spans and simultaneous equalization.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison.Refinements

open CategoryTheory

universe u v w

variable {J : Type w} [Category.{v} J] [IsCofiltered J]
  (F : J → Type u) (push : ∀ {i j : J}, (i ⟶ j) → F i → F j)
  (bij : ∀ {i j} (a : i ⟶ j), Function.Bijective (push a))
  (comp : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k) (x : F i),
    push (a ≫ b) x = push b (push a x))

include bij comp

/-- Extend one choice by means of a common refinement. -/
theorem compatible (i : J) (x : F i) :
    ∃ s : ∀ j, F j, s i = x ∧ ∀ {j k} (a : j ⟶ k), push a (s j) = s k := by
  have get (j : J) :
      ∃ (l : J) (p : l ⟶ i) (_q : l ⟶ j) (y : F l), push p y = x := by
    obtain ⟨l, p, q, _⟩ := IsCofilteredOrEmpty.cone_objs i j
    obtain ⟨y, hy⟩ := (bij p).2 x
    exact ⟨l, p, q, y, hy⟩
  choose l p q y h using get
  let s (j : J) := push (q j) (y j)
  have unique {j k : J} (f : k ⟶ i) (g : k ⟶ j) (z : F k) (hz : push f z = x) :
      push g z = s j := by
    obtain ⟨b, a, c, e⟩ := IsCofiltered.cospan f (p j)
    obtain ⟨d, hd⟩ := (bij a).2 z
    have hu : push c d = y j := by
      apply (bij (p j)).1
      rw [← comp, ← e, comp, hd, hz, h]
    have eq (u v : b ⟶ j) : push u d = push v d := by
      obtain ⟨w, hw⟩ := (bij (IsCofiltered.eqHom u v)).2 d
      rw [← hw, ← comp, ← comp, IsCofiltered.eq_condition u v]
    have en := eq (a ≫ g) (c ≫ q j)
    rw [comp, comp, hd, hu] at en
    exact en
  refine ⟨s, (unique (p i) (p i) (y i) (h i)).symm.trans (h i), ?_⟩
  intro j k a
  exact (comp (q j) a (y j)).symm.trans (unique (p j) (q j ≫ a) (y j) (h j))

end Nyll.ModuliOfCurves.Comparison.Refinements
