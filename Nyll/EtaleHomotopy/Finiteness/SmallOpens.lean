/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Noetherian
public import Mathlib.Topology.Spectral.Prespectral

/-!
# Choosing quasi-compact opens

A quasi-compact subset of the target of an étale map lifts inside
a quasi-compact open whenever it lifts inside a prescribed open.
In locally noetherian schemes, shrinking such an open preserves
quasi-compactness.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {S T : Scheme.{u}}

/-- The open subscheme of a quasi-compact open in a locally noetherian
scheme is noetherian. -/
theorem isNoetherian_open_of_compact [IsLocallyNoetherian S] (W : S.Opens)
    (h : IsCompact (W : Set S)) : AlgebraicGeometry.IsNoetherian (W : Scheme.{u}) := by
  have := LocallyOfFiniteType.isLocallyNoetherian W.ι
  have : CompactSpace (W : Scheme.{u}) := isCompact_iff_compactSpace.mp h
  exact ⟨⟩

/-- Every subset of a quasi-compact open in a locally noetherian scheme is quasi-compact. -/
theorem compact_of_subset_open [IsLocallyNoetherian S] {A W : Set S}
    (hW : IsOpen W) (hc : IsCompact W) (h : A ⊆ W) : IsCompact A := by
  let U : S.Opens := ⟨W, hW⟩
  have := isNoetherian_open_of_compact U hc
  have hr : A ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact h
  rw [← Set.image_preimage_eq_of_subset hr]
  exact (TopologicalSpace.NoetherianSpace.isCompact _).image U.ι.continuous

/-- A quasi-compact open carrying all required lifts of a compact subset. -/
theorem exists_compact_lifts (p : S ⟶ T) [Etale p] {K : Set T} (hK : IsCompact K)
    {W : Set S} (hW : IsOpen W) (h : K ⊆ p '' W) :
    ∃ A : Set S, IsCompact A ∧ IsOpen A ∧ A ⊆ W ∧ K ⊆ p '' A := by
  refine hK.induction_on ⟨∅, isCompact_empty, isOpen_empty, Set.empty_subset _,
    Set.empty_subset _⟩ ?_ ?_ ?_
  · rintro s t hst ⟨A, hc, ho, ha, ht⟩
    exact ⟨A, hc, ho, ha, hst.trans ht⟩
  · rintro s t ⟨A, hc, ho, ha, hs⟩ ⟨B, hd, hp, hb, ht⟩
    refine ⟨A ∪ B, hc.union hd, ho.union hp, Set.union_subset ha hb, ?_⟩
    rw [Set.image_union]
    exact Set.union_subset_union hs ht
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := h hx
    obtain ⟨A, hc, ho, hyA, ha⟩ :=
      PrespectralSpace.exists_isCompact_and_isOpen_between isCompact_singleton hW
        (Set.singleton_subset_iff.mpr hy)
    have he : p y ∈ p '' A := ⟨y, hyA (Set.mem_singleton y), rfl⟩
    exact ⟨p '' A, nhdsWithin_le_nhds ((p.isOpenMap A ho).mem_nhds he),
      A, hc, ho, ha, Set.Subset.rfl⟩

end EtaleHomotopy
