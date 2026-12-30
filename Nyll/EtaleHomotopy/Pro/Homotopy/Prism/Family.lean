/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Chains
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Gluing compatible families of simplices

A family of singular simplices on all finite chains respects a change
of parametrization whenever the weighted points in the poset agree.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

variable (A : Type*) [PartialOrder A] (Y : Type*) [TopologicalSpace Y]

/-- A compatible choice of singular simplex on each ordered simplex in a poset. -/
structure Family where
  /-- The singular simplices. -/
  app {m : ℕ} (g : Fin (m + 1) →o A) : C(StdSimplex ℝ (Fin (m + 1)), Y)
  /-- Compatibility with restriction and degeneracy. -/
  naturality {m n : ℕ} (a : Fin (m + 1) →o Fin (n + 1)) (g : Fin (n + 1) →o A)
    (s : StdSimplex ℝ (Fin (m + 1))) : app (g.comp a) s = app g (s.map a)

namespace Family

variable {A Y} (F : Family A Y) {m n : ℕ}

/-- Use an enumeration of the support in place of a given parametrization. -/
theorem restrict_support (g : Fin (m + 1) →o A) (s : StdSimplex ℝ (Fin (m + 1)))
    {e : Fin (n + 1) ↪o A} (he : Set.range e = (s.map g).weights.support) :
    ∃ u : StdSimplex ℝ (Fin (n + 1)), u.map e = s.map g ∧
      F.app e.toOrderHom u = F.app g s := by
  classical
  obtain ⟨k, d, hd⟩ := enumerate
    (Finset.coe_nonempty.mpr s.support_weights_nonempty) (isChain_of_trichotomous _)
  obtain ⟨v, hv⟩ := lift_weights s hd
  have h : ∀ i, g.comp d.toOrderHom i ∈ Set.range e := by
    rw [he, StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg s.nonneg,
      Finset.coe_image]
    intro i
    exact ⟨d i, hd ▸ Set.mem_range_self i, rfl⟩
  obtain ⟨b, hb⟩ := factor_orderHom _ e h
  refine ⟨v.map b, ?_, ?_⟩
  · rw [← hv, StdSimplex.map_map, StdSimplex.map_map]
    exact congrArg (fun f : Fin (k + 1) →o A ↦ v.map f) hb
  · rw [← F.naturality, hb, F.naturality]
    exact congrArg (F.app g) hv

/-- A compatible family takes the same value at two presentations of a
point with the same weights. -/
theorem eq_of_map_eq [Finite A] (g : Fin (m + 1) →o A) (s : StdSimplex ℝ (Fin (m + 1)))
    (f : Fin (n + 1) →o A) (t : StdSimplex ℝ (Fin (n + 1))) (h : s.map g = t.map f) :
    F.app g s = F.app f t := by
  obtain ⟨k, e, he⟩ := enumerate
    (Finset.coe_nonempty.mpr (s.map g).support_weights_nonempty) (chain_map g s)
  obtain ⟨u, hu, h'⟩ := F.restrict_support g s he
  rw [h] at he
  obtain ⟨v, hv, h''⟩ := F.restrict_support f t he
  have huv := hu.trans (h.trans hv.symm)
  rw [← StdSimplex.weights_inj, StdSimplex.weights_map, StdSimplex.weights_map] at huv
  rw [← h', ← h'', StdSimplex.ext (Finsupp.mapDomain_injective e.injective huv)]

end Family

end EtaleHomotopy.Prism
