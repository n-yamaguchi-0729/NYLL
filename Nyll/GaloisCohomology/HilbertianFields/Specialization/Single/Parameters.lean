/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Bivariate

/-!
# Restricting the parameter set in the single-equation criterion

The allowed values may be the image of any map, for instance the
inclusion of a subring. A single equation in one parameter still tests
simultaneous specializability in any finite dimension.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Filter

variable {K R : Type*} [Field K] {f : R → K}

/-- Specializing individual bivariate equations in a prescribed image
suffices to construct a Hilbert point with coordinates in that image. -/
theorem exists_hilbertPoint_of_single
    (h : ∀ p : K[X][X], p.Monic → 2 ≤ p.natDegree → Irreducible p → derivative p ≠ 0 →
      ∃ a : R, Irreducible (p.map (evalRingHom (f a)))) :
    ∃ D : Ultrafilter R, IsHilbertPoint K (germTuple D (fun a (_ : Unit) ↦ f a)) := by
  let x := fun a : R ↦ fun _ : Unit ↦ f a
  have : (comap x (hilbertFilter K Unit)).NeBot := by
    rw [((hilbertFilter_hasBasis_bivariate K).comap x).neBot_iff]
    rintro p ⟨hm, hd, hi, hs⟩
    exact h p hm hd hi hs
  obtain ⟨D, hD⟩ := exists_ultrafilter_le (comap x (hilbertFilter K Unit))
  exact ⟨D, isHilbertPoint_iff_tendsto.mpr (tendsto_comap.mono_left hD)⟩

/-- A single bivariate equation tests whether every separable Hilbert
set in every finite dimension meets the prescribed image coordinatewise. -/
theorem meets_hilbertFilter_iff_single (f : R → K) :
    (∀ (ι : Type) [Finite ι] (t : Set (ι → K)), t ∈ hilbertFilter K ι →
      ∃ a : ι → R, f ∘ a ∈ t) ↔
    ∀ p : K[X][X], p.Monic → 2 ≤ p.natDegree → Irreducible p → derivative p ≠ 0 →
      ∃ a : R, Irreducible (p.map (evalRingHom (f a))) := by
  constructor
  · intro h p hm hd hi hs
    obtain ⟨a, ha⟩ := h Unit _ ((hilbertFilter_hasBasis_bivariate K).mem_of_mem
      (i := p) ⟨hm, hd, hi, hs⟩)
    exact ⟨a (), ha⟩
  intro h ι _ t ht
  obtain ⟨D, hx⟩ := exists_hilbertPoint_of_single h
  obtain ⟨J, U, a, ha⟩ :=
    IsHilbertPoint.finite (ι := ι) (f := f) (x := fun i _ ↦ i) hx
  have he : ∀ᶠ j in U.toFilter, f ∘ a j ∈ t :=
    tendsto_def.mp (isHilbertPoint_iff_tendsto.mp ha) t ht
  obtain ⟨j, hj⟩ := he.exists
  exact ⟨a j, hj⟩

end HilbertianFields
