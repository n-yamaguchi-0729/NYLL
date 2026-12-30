/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.Basic

/-!
# The ideal of thin subsets

Thin sets are closed under subsets and finite unions. Equivalently a
nonthin subset meets every Hilbert set, even after removing a thin set.
-/

@[expose] public section

namespace HilbertianFields

open Filter Set

variable {K ι : Type*} [Field K] {s t : Set (ι → K)}

/-- Any subset of a thin set is thin. -/
theorem IsThin.mono (ht : IsThin t) (h : s ⊆ t) : IsThin s :=
  isThin_iff_compl_mem_hilbertFilter.mpr
    (mem_of_superset ht.compl_mem_hilbertFilter (compl_subset_compl.mpr h))

/-- The empty set is thin in every affine space. -/
theorem isThin_empty : IsThin (∅ : Set (ι → K)) := by
  rw [isThin_iff_compl_mem_hilbertFilter, compl_empty]
  exact Filter.univ_mem

/-- Thin subsets are closed under binary union. -/
theorem IsThin.union (hs : IsThin s) (ht : IsThin t) : IsThin (s ∪ t) := by
  rw [isThin_iff_compl_mem_hilbertFilter, compl_union]
  exact inter_mem hs.compl_mem_hilbertFilter ht.compl_mem_hilbertFilter

/-- Thinness of a finite union is equivalent to thinness of each member. -/
theorem isThin_iUnion_iff {α : Sort*} [Finite α] {S : α → Set (ι → K)} :
    IsThin (⋃ i, S i) ↔ ∀ i, IsThin (S i) := by
  simp only [isThin_iff_compl_mem_hilbertFilter, compl_iUnion, iInter_mem]

/-- A union over a finite subset of any index type is thin exactly when
each set indexed by this subset is thin. -/
theorem isThin_biUnion_iff {α : Type*} {A : Set α} (hA : A.Finite)
    {S : α → Set (ι → K)} :
    IsThin (⋃ i ∈ A, S i) ↔ ∀ i ∈ A, IsThin (S i) := by
  rw [isThin_iff_compl_mem_hilbertFilter, compl_iUnion₂, biInter_mem hA]
  simp only [isThin_iff_compl_mem_hilbertFilter]

/-- A nonthin subset meets every member of the Hilbert filter. -/
theorem not_isThin_iff_frequently : ¬ IsThin s ↔ ∃ᶠ a in hilbertFilter K ι, a ∈ s := by
  rw [isThin_iff_compl_mem_hilbertFilter]
  rfl

/-- Intersecting a nonthin subset with a Hilbert set preserves nonthinness. -/
theorem not_isThin_inter_of_mem (hs : ¬ IsThin s) (ht : t ∈ hilbertFilter K ι) :
    ¬ IsThin (s ∩ t) :=
  not_isThin_iff_frequently.mpr ((not_isThin_iff_frequently.mp hs).and_eventually
    (eventually_mem_set.mpr ht))

/-- Removing a thin subset preserves nonthinness. -/
theorem not_isThin_sdiff (hs : ¬ IsThin s) (ht : IsThin t) : ¬ IsThin (s \ t) :=
  not_isThin_inter_of_mem hs ht.compl_mem_hilbertFilter

/-- A Hilbert point represented by tuples lying in a set forces nonthinness
of that set. -/
theorem not_isThin_of_hilbertPoint {I : Type*} {D : Ultrafilter I} {x : I → ι → K}
    (hx : IsHilbertPoint K (germTuple D x)) (hs : ∀ᶠ i in D.toFilter, x i ∈ s) :
    ¬ IsThin s :=
  not_isThin_iff_frequently.mpr
    ((isHilbertPoint_iff_tendsto.mp hx).frequently hs.frequently)

/-- Parameter changes preserving the Hilbert filters pull thin sets back
to thin sets, possibly over a different ground field. -/
theorem IsThin.preimage {L κ : Type*} [Field L] {f : (κ → L) → ι → K}
    (hs : IsThin s) (hf : Tendsto f (hilbertFilter L κ) (hilbertFilter K ι)) :
    IsThin (f ⁻¹' s) :=
  isThin_iff_compl_mem_hilbertFilter.mpr
    (tendsto_def.mp hf _ hs.compl_mem_hilbertFilter)

end HilbertianFields
