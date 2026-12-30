/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Sequential

/-!
# Compact subsets of a sequential colimit

If a compact set met the complement of every stage, we could choose
a sequence escaping the stages. Each tail would be closed, since
its inverse image in a T₁ stage is finite. Compactness would then
force a point into all tails, contradicting the choice of the sequence.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Cell.Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
  (hs : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))))
  [∀ n, T1Space (F.obj n)]

include hc hs

/-- Every tail of a sequence escaping the stages is closed. -/
theorem tail_closed (x : ℕ → c.pt) (hx : ∀ n, x n ∉ Set.range (c.ι.app n)) (k : ℕ) :
    IsClosed (x '' Set.Ici k) := by
  apply (TopCat.isClosed_iff_of_isColimit _ hc _).mpr
  intro j
  have h : (c.ι.app j) ⁻¹' (x '' Set.Ici k) ⊆ (c.ι.app j) ⁻¹' (x '' Set.Iio j) := by
    rintro y ⟨n, _, e⟩
    refine ⟨n, lt_of_not_ge (fun h : j ≤ n ↦ hx n (range_mono c h ?_)), e⟩
    exact ⟨y, e.symm⟩
  exact ((((Set.finite_Iio j).image x).preimage (ι_injective hc hs j).injOn).subset h).isClosed

/-- Every compact subset of the colimit is contained in a single stage. -/
theorem exists_stage {S : Set c.pt} (hS : IsCompact S) :
    ∃ n, S ⊆ Set.range (c.ι.app n) := by
  by_contra h
  choose x hx hmiss using fun n ↦ Set.not_subset.mp (not_exists.mp h n)
  let T : ℕ → Set c.pt := fun k ↦ x '' Set.Ici k
  have hcl : ∀ k, IsClosed (T k) := tail_closed hc hs x hmiss
  have h0 : IsCompact (T 0) := hS.of_isClosed_subset (hcl 0) (by
    rintro _ ⟨n, _, rfl⟩
    exact hx n)
  obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    (fun k ↦ Set.image_mono (Set.Ici_subset_Ici.mpr (Nat.le_succ k)))
    (fun k ↦ ⟨x k, k, Nat.le_refl k, rfl⟩) h0 hcl
  obtain ⟨j, z, hz⟩ := Types.jointly_surjective _ (isColimitOfPreserves (forget TopCat) hc) y
  obtain ⟨n, hn, he⟩ := Set.mem_iInter.mp hy j
  exact hmiss n (range_mono c hn ⟨z, hz.trans he.symm⟩)

end EtaleHomotopy.Cell.Sequential
