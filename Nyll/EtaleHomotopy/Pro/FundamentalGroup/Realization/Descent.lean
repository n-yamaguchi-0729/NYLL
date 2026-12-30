/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Composition

/-!
# Descent of edge labels along maps bijective on vertices

When vertices are unchanged and edge cocycles are determined by their
restrictions, vertexwise intertwiners can also be checked after restriction.
This applies in particular to small singular simplices for an open cover.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X Y : SSet.{u}} (f : X ⟶ Y)

/-- Changing the frame commutes with restriction. -/
theorem change_pullback (c : EdgeCocycle G Y) (a : Y _⦋0⦌ → G) :
    (c.change a).pullback f = (c.pullback f).change (a ∘ f.app (op ⦋0⦌)) :=
  ((c.intertwines_change a).pullback f).eq_change

/-- Gluing labels on vertices suffices to glue changes of frame whenever
edge cocycles are detected by restriction. -/
theorem intertwines_of_pullback
    (hf : Function.Injective (fun c : EdgeCocycle G Y ↦ c.pullback f))
    {c d : EdgeCocycle G Y} {a : Y _⦋0⦌ → G}
    (h : (c.pullback f).Intertwines (d.pullback f) (a ∘ f.app (op ⦋0⦌))) :
    c.Intertwines d a := by
  have e : d = c.change a := hf (h.eq_change.trans (change_pullback f c a).symm)
  rw [e]
  exact c.intertwines_change a

/-- A bijection on vertices and a bijection of cocycles imply comparison. -/
theorem comparison_of_bijective (hv : Function.Bijective (f.app (op ⦋0⦌)))
    (hc : Function.Bijective (fun c : EdgeCocycle G Y ↦ c.pullback f)) :
    Comparison G f where
  lift c := by
    obtain ⟨d, rfl⟩ := hc.surjective c
    exact ⟨d, 1, Intertwines.refl _⟩
  descend c d a ha := by
    let e := Equiv.ofBijective _ hv
    have h : (a ∘ e.symm) ∘ f.app (op ⦋0⦌) = a :=
      funext fun x ↦ congrArg a (e.symm_apply_apply x)
    refine ⟨a ∘ e.symm, ⟨intertwines_of_pullback f hc.injective ?_, h⟩, ?_⟩
    · rwa [h]
    · intro b hb
      funext y
      obtain ⟨x, rfl⟩ := hv.surjective y
      exact congrFun (hb.2.trans h.symm) x

end EtaleHomotopy.EdgeCocycle
