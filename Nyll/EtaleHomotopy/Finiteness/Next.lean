/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Boundaries
public import Nyll.EtaleHomotopy.Hypercover.Operators

/-!
# Choosing the next vertical degree

Keep the images of all lower simplices, together with prescribed compact
sets. Add compact lifts of the matching loci and simultaneously enlarge
the resulting families to horizontally stable quasi-compact opens.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.BoundedRefinement

variable {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X} {N : ℕ}
  {V : Family U N} {n : ℕ} {B : Sets U n N}

/-- The images of lower simplices in degree `n`. -/
def required (V : Family U N) (n : ℕ) : Sets U n N :=
  fun s => ⋃ (m : Fin n) (a : ⦋n⦌ ⟶ ⦋m.val⦌),
    (U.row (idx s)).map a trivial trivial '' V m.val s

theorem Valid.compact_required (h : Valid V n) (s : Degree N) :
    IsCompact (required V n s) :=
  isCompact_iUnion fun m => isCompact_iUnion fun a =>
    (h.compact m.val m.isLt s).image ((U.row (idx s)).map a trivial trivial).continuous

theorem Valid.required_subset (h : Valid V n) (s : Degree N) :
    required V n s ⊆ allowed V n s :=
  Set.iUnion_subset fun m => Set.iUnion_subset fun a =>
    Set.image_subset_iff.mpr (h.mapsTo_allowed m.isLt s a)

/-- Conditions on one more vertical degree. -/
structure Next (V : Family U N) (n : ℕ) (B : Sets U n N) : Prop where
  /-- Quasi-compactness in the new degree. -/
  compact : ∀ s, IsCompact (B s)
  /-- Openness in the original hypercover. -/
  opened : ∀ s, IsOpen (B s)
  /-- Stability under all horizontal operators in range. -/
  horizontal : Stable U n B
  /-- Faces in the smaller degrees belong to the previously chosen opens. -/
  inside : ∀ s, B s ⊆ allowed V n s
  /-- Every simplex induced from a lower degree is retained. -/
  up : ∀ {m : ℕ}, m < n → ∀ (s : Degree N) (a : ⦋n⦌ ⟶ ⦋m⦌),
    Set.MapsTo ((U.row (idx s)).map a trivial trivial) (V m s) (B s)
  /-- The restricted comparison covers all required boundaries. -/
  covers : ∀ s, boundaries V n s ⊆ (U.row (idx s)).comparison n trivial '' B s

theorem Next.self (h : Next V n B) (s : Degree N) (a : ⦋n⦌ ⟶ ⦋n⦌) :
    Set.MapsTo ((U.row (idx s)).map a trivial trivial) (B s) (B s) := by
  intro x hx
  by_cases ha : a = 𝟙 _
  · rw [ha, EtaleDiagram.map_id]
    exact hx
  have hm := RigidDiagram.Layer.end_factor a ha
  rw [← image.fac a, EtaleDiagram.map_comp _ _ _ trivial trivial trivial]
  exact h.up hm s (factorThruImage a) (mem_allowed.mp (h.inside s hx) _ hm (image.ι a))

theorem covers_allowed (V : Family U N) (n : ℕ) (s : Degree N) :
    boundaries V n s ⊆ (U.row (idx s)).comparison n trivial '' allowed V n s := by
  intro x hx
  obtain ⟨y, rfl⟩ := ((U.row (idx s)).surjective n).surj x
  exact ⟨y, hx, rfl⟩

/-- Extend the choice while retaining any extra compact subsets with permitted faces. -/
theorem Valid.exists_next (h : Valid V n) (hb : NoetherianLevels X) (seed : Sets U n N)
    (hc : ∀ s, IsCompact (seed s)) (hs : ∀ s, seed s ⊆ allowed V n s) :
    ∃ B : Sets U n N, Next V n B ∧ ∀ s, seed s ⊆ B s := by
  have := hb.locallyNoetherian
  choose A hA _ hW hL using fun s =>
    exists_compact_lifts ((U.row (idx s)).comparison n trivial)
      (h.compact_boundaries hb s) (h.open_allowed s) (covers_allowed V n s)
  obtain ⟨B, hB, hp⟩ := exists_stable_opens
    (fun s => A s ∪ required V n s ∪ seed s) (allowed V n)
    (fun s => ((hA s).union (h.compact_required s)).union (hc s))
    h.open_allowed h.stable_allowed
    (fun s => Set.union_subset (Set.union_subset (hW s) (h.required_subset s)) (hs s))
  refine ⟨B, ⟨fun s => (hp s).1, fun s => (hp s).2.1, hB,
    fun s => (hp s).2.2.2, ?_, ?_⟩, fun s _ hx => (hp s).2.2.1 (Or.inr hx)⟩
  · intro m hm s a x hx
    exact (hp s).2.2.1 (Or.inl (Or.inr (Set.mem_iUnion.mpr
      ⟨⟨m, hm⟩, Set.mem_iUnion.mpr ⟨a, x, hx, rfl⟩⟩)))
  · intro s
    exact (hL s).trans (Set.image_mono fun _ hx => (hp s).2.2.1 (Or.inl (Or.inl hx)))

end EtaleHomotopy.BoundedRefinement
