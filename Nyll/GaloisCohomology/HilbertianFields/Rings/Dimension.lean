/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Basic
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Dimension

/-!
# Testing integral specialization on the line

Pulling the Hilbert filter back along the coefficient map allows one to
iterate a univariate arithmetic specialization in any finite dimension.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- A ring of allowed parameters meets all Hilbert sets precisely when
the corresponding pullbacks of the Hilbert filters are proper. -/
theorem isHilbertianOver_iff_neBot :
    IsHilbertianOver R K ↔ ∀ (ι : Type) [Finite ι],
      (comap (fun a => algebraMap R K ∘ a) (hilbertFilter K ι)).NeBot := by
  refine ⟨fun h ι _ => comap_neBot_iff.mpr ?_, fun h ι _ s q hq hs => ?_⟩
  · intro t ht
    obtain ⟨s, q, hq, hs, he⟩ := mem_hilbertFilter_iff.mp ht
    obtain ⟨a, ha⟩ := h ι s q hq hs
    exact ⟨a, he ha⟩
  · exact comap_neBot_iff.mp (h ι) _ (hilbertSet_mem_hilbertFilter hq hs)

/-- Realize a Hilbert point by a tuple of integral parameters. -/
theorem IsHilbertianOver.exists_hilbertPoint (h : IsHilbertianOver R K) (ι : Type)
    [Finite ι] : ∃ D : Ultrafilter (ι → R),
      IsHilbertPoint K (germTuple D (fun a => algebraMap R K ∘ a)) := by
  have := isHilbertianOver_iff_neBot.mp h ι
  obtain ⟨D, hD⟩ := Filter.exists_ultrafilter_le
    (comap (fun a => algebraMap R K ∘ a) (hilbertFilter K ι))
  exact ⟨D, isHilbertPoint_iff_tendsto.mpr (tendsto_iff_comap.mpr hD)⟩

/-- A single parameter constrained to the image of the ring is enough. -/
theorem isHilbertianOver_iff_one_parameter :
    IsHilbertianOver R K ↔
      (comap (fun a => algebraMap R K ∘ a) (hilbertFilter K Unit)).NeBot := by
  refine ⟨fun h => isHilbertianOver_iff_neBot.mp h Unit, fun h => ?_⟩
  obtain ⟨D, hD⟩ := Filter.exists_ultrafilter_le
    (comap (fun a => algebraMap R K ∘ a) (hilbertFilter K Unit))
  have hx := isHilbertPoint_iff_tendsto.mpr (tendsto_iff_comap.mpr hD)
  intro ι _ s q hq hs
  obtain ⟨J, U, a, ha⟩ :=
    IsHilbertPoint.finite (ι := ι) (x := id) (f := algebraMap R K) hx
  obtain ⟨j, hj⟩ := (ha.eventually_mem_hilbertSet s q hq hs).exists
  exact ⟨a j, hj⟩

end HilbertianFields
