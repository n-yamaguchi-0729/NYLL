/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticFamily
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.ExceptionalLocus
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.PrimitiveElement
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.ScaleRoots
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# One monic equation inside a separable Hilbert set

For a nonempty set of parameters the auxiliary quadratic family guarantees
a primitive element of degree at least two. Scale its roots to absorb
both the given exceptional polynomial and the additional exceptional
locus needed to specialize the generic implication. This gives the
one-equation reduction of Fried–Jarden, Lemma 13.1.6.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

universe u v

variable {K : Type u} [Field K] {ι : Type v}

/-- The Hilbert set of a single polynomial with no additional exclusion
is exactly its irreducibility locus. -/
theorem mem_hilbertSet_singleton_one {p : Polynomial (MvPolynomial ι K)} {a : ι → K} :
    a ∈ hilbertSet {p} 1 ↔ Irreducible (p.map (MvPolynomial.eval a)) := by
  simp only [hilbertSet, Set.mem_ofPred_eq, map_one, Finset.mem_singleton, forall_eq,
    and_iff_right one_ne_zero]

/-- Scaling the roots of a monic equation of degree at least two absorbs
the exceptional polynomial without changing the Hilbert set. -/
theorem hilbertSet_scaleRoots_eq {p : Polynomial (MvPolynomial ι K)} (hm : p.Monic)
    (hd : 2 ≤ p.natDegree) (q : MvPolynomial ι K) :
    hilbertSet {p.scaleRoots q} 1 = hilbertSet {p} q := by
  ext a
  rw [mem_hilbertSet_singleton_one, irreducible_map_scaleRoots_iff hm hd]
  simp only [hilbertSet, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq]

/-- Every separable Hilbert set with at least one parameter contains
one defined by a single monic separable irreducible equation of degree
at least two with no exceptional polynomial. -/
theorem exists_monic_irreducible_hilbertSet_subset [Nonempty ι]
    {s : Finset (Polynomial (MvPolynomial ι K))} {q : MvPolynomial ι K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable) :
    ∃ p : Polynomial (MvPolynomial ι K), p.Monic ∧ 2 ≤ p.natDegree ∧ Irreducible p ∧
      Irreducible (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))) ∧
      (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable ∧
      hilbertSet {p} 1 ⊆ hilbertSet s q := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let g := quadraticFamily (MvPolynomial.X (R := K) i)
  let j := algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  have hg : Irreducible (g.map j) := quadraticFamily_irreducible K ι i
  have hgs : (g.map j).Separable := by
    unfold g at hg ⊢
    rw [quadraticFamily_map] at hg ⊢
    exact quadraticFamily_separable hg
  have ht (f) (hf : f ∈ insert g s) : Irreducible (f.map j) ∧ (f.map j).Separable := by
    rcases Finset.mem_insert.mp hf with rfl | h
    · exact ⟨hg, hgs⟩
    exact hs f h
  obtain ⟨p, hm, hd, hi, hsep, hgen⟩ :=
    exists_generic_irreducibility_test.{_, _, max u v} (FractionRing (MvPolynomial ι K))
      (insert g s) ht (Finset.mem_insert_self _ _) (quadraticFamily_monic _)
  have hdeg : 2 ≤ p.natDegree := (quadraticFamily_natDegree _).symm.trans_le hd
  obtain ⟨r, hr, he⟩ := exists_exception_of_generic_test p (by omega) _ hgen
  have hn : j (q * r) ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr
    (mul_ne_zero hq hr)
  have hm' := (monic_scaleRoots_iff (q * r)).mpr hm
  have hi' := (irreducible_map_scaleRoots_iff hm hdeg (q * r) j).mpr ⟨hn, hi⟩
  refine ⟨p.scaleRoots (q * r), hm', by rw [natDegree_scaleRoots]; exact hdeg,
    hm'.irreducible_iff_irreducible_map_fraction_map.mpr hi', hi', ?_, ?_⟩
  · rw [map_scaleRoots _ _ _ (by rw [hm.leadingCoeff, map_one]; exact one_ne_zero)]
    exact separable_scaleRoots (hm.map _) hi hsep hn
  rw [hilbertSet_scaleRoots_eq hm hdeg]
  intro a ha
  obtain ⟨ha, hp⟩ := ha
  rw [map_mul, mul_ne_zero_iff] at ha
  exact ⟨ha.1, fun f hf ↦ he a ha.2 (hp p (Finset.mem_singleton_self _)) f
    (Finset.mem_insert_of_mem hf)⟩

end HilbertianFields
