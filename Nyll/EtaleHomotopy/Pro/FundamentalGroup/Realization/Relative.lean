/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gluing

/-!
# Relative lifting of transport

In a square with comparisons as its vertical sides, a chosen lift on a
subcomplex can be extended unchanged when the lower inclusion is a mono.
The change of frame correcting an arbitrary lift on the subcomplex is
first descended, then extended on vertices.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {A B A' B' : SSet.{u}}
  {f : A ⟶ B} {g : A' ⟶ B'} {α : A ⟶ A'} {β : B ⟶ B'}

/-- A change of frame for a lift restricts along a commutative square. -/
theorem Intertwines.restrict {c : EdgeCocycle G B} {d : EdgeCocycle G B'}
    {u : B _⦋0⦌ → G} (h : c.Intertwines (d.pullback β) u) (w : f ≫ β = α ≫ g) :
    (c.pullback f).Intertwines ((d.pullback g).pullback α) (restrictLabel 0 f u) := by
  rw [← pullback_comp, ← w]
  exact h.pullback f

omit [Group G] in
/-- Restricting a vertex label twice depends only on the composite. -/
theorem restrictLabel_square (w : f ≫ β = α ≫ g) (a : B' _⦋0⦌ → G) :
    restrictLabel 0 f (restrictLabel 0 β a) =
      restrictLabel 0 α (restrictLabel 0 g a) :=
  congrArg (fun z ↦ restrictLabel 0 z a) w

/-- Extend a chosen lift of the restriction to a lift on the entire complex. -/
theorem Comparison.relative [Mono g] (hα : Comparison G α) (hβ : Comparison G β)
    (w : f ≫ β = α ≫ g) (c : EdgeCocycle G B) (d : EdgeCocycle G A') (a : A _⦋0⦌ → G)
    (ha : (c.pullback f).Intertwines (d.pullback α) a) :
    ∃ e : EdgeCocycle G B', ∃ b : B _⦋0⦌ → G,
      c.Intertwines (e.pullback β) b ∧ e.pullback g = d ∧ restrictLabel 0 f b = a := by
  obtain ⟨e, u, hu⟩ := hβ.lift c
  obtain ⟨v, ⟨hv, ev⟩, -⟩ := hα.descend (e.pullback g) d _
    ((hu.restrict w).symm.trans ha)
  have hi : Function.Injective (g.app (op ⦋0⦌)) := (mono_iff_injective _).mp inferInstance
  let z := Function.extend (g.app (op ⦋0⦌)) v 1
  have ez : restrictLabel 0 g z = v := funext (hi.extend_apply v 1)
  refine ⟨e.change z, _, hu.trans ((e.intertwines_change z).pullback β), ?_, ?_⟩
  · rw [change_pullback, hv.eq_change]
    exact congrArg (e.pullback g).change ez
  · change restrictLabel 0 f (restrictLabel 0 β z) * restrictLabel 0 f u = a
    rw [restrictLabel_square w, ez]
    exact (congrArg (fun p ↦ p * restrictLabel 0 f u) ev).trans (inv_mul_cancel_right _ _)

end EtaleHomotopy.EdgeCocycle
