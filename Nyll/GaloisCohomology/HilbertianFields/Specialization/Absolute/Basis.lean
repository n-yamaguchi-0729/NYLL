/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.Point
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Dimension

/-!
# The absolute root-avoidance basis of the Hilbert filter

Fried–Jarden, Lemmas 14.1.2 and 14.2.3. The argument works in arbitrary
characteristic. There is no separate exceptional polynomial and no
assumption that the field is already infinite.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K ι : Type*} [Field K]

/-- Every member of the separable Hilbert filter contains the common
root-avoidance locus of finitely many absolutely irreducible equations.
There need only be one parameter available. -/
theorem hilbertFilter_hasBasis_absolute (K ι : Type*) [Field K] [Nonempty ι] :
    (hilbertFilter K ι).HasBasis
      (fun s : Finset (Polynomial (MvPolynomial ι K)) =>
        ∀ p ∈ s, IsAbsoluteRootObstruction p)
      (fun s => {a | ∀ p ∈ s, ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0}) := by
  classical
  apply hasBasis_iff.mpr
  intro t
  constructor
  · intro ht
    by_contra hn
    let A := {p : Polynomial (MvPolynomial ι K) // IsAbsoluteRootObstruction p}
    have hbad (s : Finset A) : ∃ a : ι → K, a ∉ t ∧
        ∀ p ∈ s, ∀ b : K, eval₂ (MvPolynomial.eval a) b p.val ≠ 0 := by
      by_contra! h
      apply hn
      refine ⟨s.image Subtype.val, ?_, ?_⟩
      · intro p hp
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
        exact q.property
      · intro a ha
        by_contra hat
        obtain ⟨p, hp, b, hb⟩ := h a hat
        exact ha _ (Finset.mem_image_of_mem _ hp) b hb
    choose x hx using hbad
    let D : Ultrafilter (Finset A) := Ultrafilter.of atTop
    have hD : IsHilbertPoint K (germTuple D x) := by
      apply isHilbertPoint_of_absolute_avoidance
      intro p hp
      apply Eventually.filter_mono (Ultrafilter.of_le _)
      let q : A := ⟨p, hp⟩
      exact (eventually_ge_atTop ({q} : Finset A)).mono fun s hs =>
        (hx s).2 q (hs (Finset.mem_singleton_self q))
    obtain ⟨s, hs⟩ := ((isHilbertPoint_iff_tendsto.mp hD).eventually
      (show ∀ᶠ a in hilbertFilter K ι, a ∈ t from ht)).exists
    exact (hx s).1 hs
  · rintro ⟨s, hs, hst⟩
    exact Filter.mem_of_superset ((eventually_all_finite s.finite_toSet).mpr
      fun p hp => (hs p hp).eventually) hst

/-- Hilbertianity can be tested by simultaneous root avoidance for
absolutely irreducible equations in one parameter. -/
theorem isHilbertian_iff_absolute_avoidance :
    IsHilbertian K ↔ ∀ s : Finset (Polynomial (MvPolynomial Unit K)),
      (∀ p ∈ s, IsAbsoluteRootObstruction p) →
      ∃ a : Unit → K, ∀ p ∈ s, ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 := by
  rw [isHilbertian_iff_one_parameter, (hilbertFilter_hasBasis_absolute K Unit).neBot_iff]
  exact ⟨fun h s hs => h (i := s) hs, fun h s hs => h s hs⟩

end HilbertianFields
