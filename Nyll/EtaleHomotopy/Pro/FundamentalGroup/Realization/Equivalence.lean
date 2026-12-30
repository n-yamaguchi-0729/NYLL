/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gauge
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeRepresentation

/-!
# Comparison for an equivalence of fundamental groupoids

Changes of frame are precisely natural transformations between transport
functors. A map inducing an equivalence of fundamental groupoids has
both the lifting and the descent property.
-/

@[expose] public section

open CategoryTheory Opposite SSet.FundamentalGroupoid
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X Y : SSet.{u}}

/-- The natural transformation corresponding to a change of frame has
the vertex labels as its components. -/
theorem intertwines_iff (c d : EdgeCocycle G X) (a : X _⦋0⦌ → G) :
    c.Intertwines d a ↔
      ∃ η : c.monodromy ⟶ d.monodromy, ∀ x : X _⦋0⦌, (η.app (.mk x) : G) = a x := by
  constructor
  · intro h
    refine ⟨SSet.FundamentalGroupoid.natTransMk a ?_, fun _ ↦ rfl⟩
    intro y z e
    rw [monodromy_homMk, monodromy_homMk]
    have he := h e.edge
    rw [e.src_eq, e.tgt_eq] at he
    exact he.symm
  · rintro ⟨η, hη⟩ e
    rw [← hη, ← hη]
    have he := η.naturality (homMk (SSet.Edge.mk' e))
    rw [monodromy_homMk, monodromy_homMk] at he
    exact he.symm

/-- A map inducing an equivalence of fundamental groupoids is a comparison. -/
theorem Comparison.of_isEquivalence (G : Type v) [Group G] (f : X ⟶ Y)
    [(SSet.mapFundamentalGroupoid f).IsEquivalence] : Comparison G f where
  lift c := by
    let E := (SSet.mapFundamentalGroupoid f).asEquivalence
    let η := Functor.whiskerRight E.unitIso.hom c.monodromy
    refine ⟨ofMonodromy (E.inverse ⋙ c.monodromy), fun x ↦ η.app (.mk x), ?_⟩
    rw [intertwines_iff, monodromy_pullback, monodromy_ofMonodromy]
    exact ⟨η, fun _ ↦ rfl⟩
  descend c d a ha := by
    let E := (SSet.mapFundamentalGroupoid f).asEquivalence.symm.congrLeft (E := SingleObj G)
    rw [intertwines_iff, monodromy_pullback, monodromy_pullback] at ha
    obtain ⟨η, hη⟩ := ha
    let z := E.functor.preimage (X := c.monodromy) (Y := d.monodromy) η
    have hz : E.functor.map z = η := E.functor.map_preimage _
    refine ⟨fun y ↦ z.app (.mk y), ⟨(intertwines_iff _ _ _).mpr ⟨z, fun _ ↦ rfl⟩, ?_⟩, ?_⟩
    · exact funext fun x ↦ (NatTrans.congr_app hz (.mk x)).trans (hη x)
    · rintro b ⟨hb, eb⟩
      obtain ⟨θ, eθ⟩ := (intertwines_iff _ _ _).mp hb
      have eq : θ = z := by
        apply E.functor.map_injective
        rw [hz]
        refine NatTrans.ext (funext ?_)
        rintro ⟨x⟩
        exact (eθ _).trans ((congrFun eb x).trans (hη x).symm)
      exact funext fun y ↦ (eθ _).symm.trans (NatTrans.congr_app eq (.mk y))

end EtaleHomotopy.EdgeCocycle
