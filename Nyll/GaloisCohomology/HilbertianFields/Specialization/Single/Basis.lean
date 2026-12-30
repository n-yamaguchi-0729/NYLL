/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Inclusion
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Dimension
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The single-equation basis of the Hilbert filter

This basis uses only predicates on polynomial rings. For monic
irreducible polynomials the nonvanishing of the derivative detects
separability over the fraction field. Nontriviality of the resulting
basis in one parameter gives the single-equation criterion.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

/-- For a monic irreducible over an integrally closed domain, separability
over its fraction field can be checked before extending scalars. -/
theorem generic_separable_iff_derivative_ne_zero {R : Type*} [CommRing R]
    [IsIntegrallyClosed R] (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]
    {p : R[X]} (hm : p.Monic) (hi : Irreducible p) :
    (p.map (algebraMap R F)).Separable ↔ derivative p ≠ 0 := by
  have hi' : Irreducible (p.map (algebraMap R F)) :=
    hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  rw [separable_iff_derivative_ne_zero hi', derivative_map,
    Polynomial.map_ne_zero_iff (IsFractionRing.injective R F)]

/-- A basis of the separable Hilbert filter indexed by individual monic
irreducible polynomials of degree at least two with nonzero derivative. -/
theorem hilbertFilter_hasBasis_single (K ι : Type*) [Field K] [Nonempty ι] :
    (hilbertFilter K ι).HasBasis
      (fun p : Polynomial (MvPolynomial ι K) ↦
        p.Monic ∧ 2 ≤ p.natDegree ∧ Irreducible p ∧ derivative p ≠ 0)
      (fun p ↦ {a | Irreducible (p.map (MvPolynomial.eval a))}) := by
  apply hasBasis_iff.mpr
  intro t
  rw [mem_hilbertFilter_iff]
  constructor
  · rintro ⟨s, q, hq, hs, hst⟩
    obtain ⟨p, hm, hd, hi, _, hsep, hp⟩ := exists_monic_irreducible_hilbertSet_subset hq hs
    exact ⟨p, ⟨hm, hd, hi, (generic_separable_iff_derivative_ne_zero _ hm hi).mp hsep⟩,
      fun _ ha ↦ hst (hp (mem_hilbertSet_singleton_one.mpr ha))⟩
  rintro ⟨p, ⟨hm, _, hi, hd⟩, ht⟩
  refine ⟨{p}, 1, one_ne_zero, ?_, fun _ ha ↦ ht (mem_hilbertSet_singleton_one.mp ha)⟩
  intro f hf
  obtain rfl := Finset.mem_singleton.mp hf
  exact ⟨hm.irreducible_iff_irreducible_map_fraction_map.mp hi,
    (generic_separable_iff_derivative_ne_zero _ hm hi).mpr hd⟩

/-- Testing a single monic equation in one parameter suffices, even
without allowing an auxiliary nonvanishing condition. -/
theorem isHilbertian_iff_single_unit {K : Type*} [Field K] :
    IsHilbertian K ↔ ∀ p : Polynomial (MvPolynomial Unit K), p.Monic → 2 ≤ p.natDegree →
      Irreducible p → derivative p ≠ 0 →
        ∃ a : Unit → K, Irreducible (p.map (MvPolynomial.eval a)) := by
  rw [isHilbertian_iff_one_parameter, (hilbertFilter_hasBasis_single K Unit).neBot_iff]
  exact ⟨fun h p hm hd hi hs ↦ h (i := p) ⟨hm, hd, hi, hs⟩,
    fun h p hp ↦ h p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2⟩

end HilbertianFields
