/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.AffineSpace
public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.Density
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Dimension

/-!
# Nonthin sets of integral parameters

Relative Hilbertianity is equivalent to nonthinness of the image of
the ring of allowed parameters in any positive finite dimension.
Consequently a thin subset omits infinitely many integral tuples.
-/

@[expose] public section

namespace HilbertianFields

open Filter Set

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]

/-- The tuples with coordinates from a Hilbertian ring of parameters
are nonthin, including when the field is larger than the fraction field. -/
theorem IsHilbertianOver.not_isThin_range (h : IsHilbertianOver R K)
    (ι : Type*) [Finite ι] :
    ¬ IsThin (range fun a : ι → R => algebraMap R K ∘ a) := by
  obtain ⟨D, hx⟩ := h.exists_hilbertPoint Unit
  obtain ⟨J, U, a, ha⟩ := IsHilbertPoint.finite (ι := ι) (x := id) (f := algebraMap R K) hx
  exact not_isThin_of_hilbertPoint ha (Eventually.of_forall fun j => mem_range_self (a j))

/-- Relative Hilbertianity can be tested by nonthinness of the integral
tuples in one affine space of positive finite dimension. -/
theorem isHilbertianOver_iff_not_isThin_range (R K ι : Type*) [CommRing R] [Field K]
    [Algebra R K] [Finite ι] [Nonempty ι] :
    IsHilbertianOver R K ↔ ¬ IsThin (range fun a : ι → R => algebraMap R K ∘ a) := by
  refine ⟨fun h => h.not_isThin_range ι, fun h => ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hline : ¬ IsThin (range fun a : Unit → R => algebraMap R K ∘ a) := by
    intro ht
    apply h
    apply (ht.preimage_projection (fun _ => i) (Function.injective_of_subsingleton _)).mono
    rintro _ ⟨a, rfl⟩
    exact ⟨fun _ => a i, rfl⟩
  rw [isHilbertianOver_iff_one_parameter, comap_neBot_iff]
  intro t ht
  obtain ⟨x, hx, a, rfl⟩ := frequently_iff.mp (not_isThin_iff_frequently.mp hline) ht
  exact ⟨a, hx⟩

/-- A thin subset omits infinitely many integral tuples of positive dimension. -/
theorem IsHilbertianOver.infinite_avoiding_thin (h : IsHilbertianOver R K)
    {ι : Type*} [Finite ι] [Nonempty ι] {s : Set (ι → K)} (hs : IsThin s) :
    {a : ι → R | algebraMap R K ∘ a ∉ s}.Infinite := by
  let f := fun a : ι → R => algebraMap R K ∘ a
  intro hfin
  apply not_isThin_sdiff (h.not_isThin_range ι) hs
  apply (isThin_of_finite (hfin.image f)).mono
  rintro _ ⟨⟨a, rfl⟩, ha⟩
  exact ⟨a, ha, rfl⟩

end HilbertianFields
