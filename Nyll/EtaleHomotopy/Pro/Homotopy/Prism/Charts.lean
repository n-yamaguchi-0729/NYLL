/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Coupling
public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Family

/-!
# Finite triangulation of the geometric prism

The charts of the prism are indexed by monotone maps into the product
of the two vertex orders. A finite cover is obtained by enumerating
nonempty chains in that product.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

variable {n m k : ℕ}

/-- Geometric chart associated to a chain of vertices. -/
noncomputable def chart (g : Fin (m + 1) →o Fin n × Fin 2)
    (s : StdSimplex ℝ (Fin (m + 1))) : StdSimplex ℝ (Fin n) × unitInterval :=
  coord (s.map g)

/-- Each chart is continuous. -/
theorem continuous_chart (g : Fin (m + 1) →o Fin n × Fin 2) : Continuous (chart g) :=
  continuous_coord.comp (StdSimplex.continuous_map ℝ g)

/-- Each point lies in some chart. -/
theorem exists_chart (z : StdSimplex ℝ (Fin n) × unitInterval) :
    ∃ (m : ℕ) (g : Fin (m + 1) →o Fin n × Fin 2) (s : StdSimplex ℝ (Fin (m + 1))),
      chart g s = z := by
  obtain ⟨p, hp, rfl⟩ := exists_ordered_coord z
  obtain ⟨m, e, he⟩ := enumerate (Finset.coe_nonempty.mpr p.support_weights_nonempty) hp
  obtain ⟨s, rfl⟩ := lift_weights p he
  exact ⟨m, e.toOrderHom, s, rfl⟩

/-- A finite index set for the closed covering of the prism. -/
abbrev Chains (n : ℕ) :=
  {S : Set (Fin n × Fin 2) // S.Nonempty ∧ IsChain (· < ·) S}

/-- The charts coming from the nonempty chains cover the prism. -/
theorem finite_cover (n : ℕ) :
    ∃ (m : Chains n → ℕ) (g : ∀ i, Fin (m i + 1) →o Fin n × Fin 2),
      ∀ z, ∃ i, z ∈ Set.range (chart (g i)) := by
  choose m e he using fun i : Chains n ↦ enumerate i.property.1 i.property.2
  refine ⟨m, fun i ↦ (e i).toOrderHom, fun z ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := exists_ordered_coord z
  let i : Chains n := ⟨_, Finset.coe_nonempty.mpr p.support_weights_nonempty, hp⟩
  obtain ⟨s, hs⟩ := lift_weights p (he i)
  exact ⟨i, s, congrArg coord hs⟩

/-- The chart maps agree on two points exactly if their weights agree. -/
theorem chart_eq_iff (g : Fin (m + 1) →o Fin n × Fin 2)
    (s : StdSimplex ℝ (Fin (m + 1))) (f : Fin (k + 1) →o Fin n × Fin 2)
    (t : StdSimplex ℝ (Fin (k + 1))) : chart g s = chart f t ↔ s.map g = t.map f :=
  ⟨Ordered.eq (chain_map g s) (chain_map f t), congrArg coord⟩

end EtaleHomotopy.Prism
