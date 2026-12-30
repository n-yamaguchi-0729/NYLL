/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Zariski density of nonthin sets

We send a rational tuple to the kernel of evaluation, a point of the
prime spectrum of the polynomial ring. Nonthinness forces density in
the whole spectrum.
-/

@[expose] public section

namespace HilbertianFields

open Set

variable {K ι : Type*} [Field K] {s : Set (ι → K)}

/-- Any subset of the zero locus of a nonzero polynomial is thin. -/
theorem isThin_of_eval_eq_zero {q : MvPolynomial ι K} (hq : q ≠ 0)
    (h : ∀ a ∈ s, MvPolynomial.eval a q = 0) : IsThin s :=
  ⟨q, ∅, hq, fun _ hp => (Finset.notMem_empty _ hp).elim, fun a ha => Or.inl (h a ha)⟩

/-- A polynomial vanishing on a nonthin subset of affine space is zero. -/
theorem eq_zero_of_not_isThin (hs : ¬ IsThin s) {q : MvPolynomial ι K}
    (h : ∀ a ∈ s, MvPolynomial.eval a q = 0) : q = 0 :=
  by_contra fun hq => hs (isThin_of_eval_eq_zero hq h)

/-- The point of the affine spectrum corresponding to a tuple of field elements. -/
noncomputable def affinePoint (a : ι → K) : PrimeSpectrum (MvPolynomial ι K) :=
  ⟨(MvPolynomial.eval a).ker, (MvPolynomial.eval a).ker_isPrime⟩

/-- The evaluation criterion for a set of tuples to be Zariski dense in
the affine spectrum. -/
theorem dense_affinePoint_of_eval_test
    (h : ∀ q : MvPolynomial ι K, (∀ a ∈ s, MvPolynomial.eval a q = 0) → q = 0) :
    Dense (affinePoint '' s) := by
  have hzero : PrimeSpectrum.vanishingIdeal (affinePoint '' s) = ⊥ := by
    apply bot_unique
    intro q hq
    apply Ideal.mem_bot.mpr
    refine h q fun a ha => ?_
    exact RingHom.mem_ker.mp ((PrimeSpectrum.mem_vanishingIdeal _ _).mp hq
      (affinePoint a) (mem_image_of_mem _ ha))
  rw [dense_iff_closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    hzero, PrimeSpectrum.zeroLocus_bot]

/-- Fried–Jarden, Remark 14.5.2(b), in affine coordinates. Nonthin
rational points are Zariski dense in the affine spectrum. -/
theorem dense_affinePoint_of_not_isThin (hs : ¬ IsThin s) :
    Dense (affinePoint '' s) :=
  dense_affinePoint_of_eval_test fun _ => eq_zero_of_not_isThin hs

/-- In positive dimension a single rational point is thin. -/
theorem isThin_singleton [Nonempty ι] (a : ι → K) : IsThin {a} := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  let q : MvPolynomial ι K := MvPolynomial.X i - MvPolynomial.C (a i)
  have hq : q ≠ 0 := by
    intro he
    have h := congrArg (MvPolynomial.eval (fun _ : ι => 1 + a i)) he
    rw [map_zero] at h
    unfold q at h
    rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, add_sub_cancel_right] at h
    exact one_ne_zero h
  apply isThin_of_eval_eq_zero hq
  intro b hb
  obtain rfl := mem_singleton_iff.mp hb
  unfold q
  rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]

/-- All finite subsets are thin as soon as there is a parameter. -/
theorem isThin_of_finite [Nonempty ι] (hs : s.Finite) : IsThin s := by
  have h : IsThin (⋃ a ∈ s, ({a} : Set (ι → K))) :=
    (isThin_biUnion_iff hs).mpr fun a _ => isThin_singleton a
  exact h.mono fun a ha => mem_iUnion₂.mpr ⟨a, ha, mem_singleton a⟩

end HilbertianFields
