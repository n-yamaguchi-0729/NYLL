/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gauge

/-!
# Functoriality of comparison for edge cocycles

Comparisons compose. We also record the fully faithful part separately
in a form suited to proving equality on a union of subcomplexes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle.Comparison

variable {G : Type v} [Group G] {X Y Z : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- Changes of frame agreeing on a comparison agree everywhere. -/
theorem ext (h : Comparison G f) {c d : EdgeCocycle G Y} {a b : Y _⦋0⦌ → G}
    (ha : c.Intertwines d a) (hb : c.Intertwines d b)
    (e : a ∘ f.app (op ⦋0⦌) = b ∘ f.app (op ⦋0⦌)) : a = b :=
  (h.descend c d _ (hb.pullback f)).unique ⟨ha, e⟩ ⟨hb, rfl⟩

/-- The identity has the comparison property. -/
theorem id (G : Type v) [Group G] (X : SSet.{u}) : Comparison G (𝟙 X) where
  lift c := ⟨c, 1, Intertwines.refl c⟩
  descend _ _ a ha := ⟨a, ⟨ha, rfl⟩, fun _ hb ↦ hb.2⟩

/-- Composition of comparisons. -/
theorem comp (hf : Comparison G f) (hg : Comparison G g) : Comparison G (f ≫ g) where
  lift c := by
    obtain ⟨d, a, ha⟩ := hf.lift c
    obtain ⟨e, b, hb⟩ := hg.lift d
    exact ⟨e, _, ha.trans (hb.pullback f)⟩
  descend c d a ha := by
    obtain ⟨b, ⟨hb, eb⟩, ub⟩ := hf.descend (c.pullback g) (d.pullback g) a ha
    obtain ⟨p, ⟨hp, ep⟩, up⟩ := hg.descend c d b hb
    refine ⟨p, ⟨hp, ?_⟩, fun q hq ↦ up q ⟨hq.1, ub _ ⟨hq.1.pullback g, hq.2⟩⟩⟩
    exact (congrArg (fun z ↦ z ∘ f.app (op ⦋0⦌)) ep).trans eb

/-- Isomorphisms are comparisons. -/
theorem of_iso (G : Type v) [Group G] (e : X ≅ Y) : Comparison G e.hom where
  lift c := by
    refine ⟨c.pullback e.inv, 1, ?_⟩
    rw [← pullback_comp, e.hom_inv_id, pullback_id]
    exact Intertwines.refl _
  descend c d a ha := by
    have h := ha.pullback e.inv
    rw [← pullback_comp, ← pullback_comp, e.inv_hom_id, pullback_id, pullback_id] at h
    refine ⟨_, ⟨h, ?_⟩, fun q hq ↦ ?_⟩
    · exact funext fun z ↦ congrArg a (ConcreteCategory.congr_hom
        (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) z)
    · rw [← hq.2]
      funext z
      have hz : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) z) = z :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) z
      exact congrArg q hz.symm

end EtaleHomotopy.EdgeCocycle.Comparison
