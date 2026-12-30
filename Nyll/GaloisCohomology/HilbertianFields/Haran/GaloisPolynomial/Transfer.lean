/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.GaloisPolynomial.RootField
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Transport of Galois polynomials

A coefficient extension preserves the Galois condition whenever the
polynomial stays irreducible. In particular, changing the presentation
of a fraction field does not affect this condition.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {F K : Type*} [Field F] [Field K] {p : F[X]}

/-- A Galois polynomial remains Galois after extending coefficients if it
remains irreducible. -/
theorem IsGaloisPolynomial.map (hp : IsGaloisPolynomial p) (f : F →+* K)
    (hi : Irreducible (p.map f)) : IsGaloisPolynomial (p.map f) := by
  refine ⟨hi, hp.2.1.map, ?_⟩
  let j := AdjoinRoot.map f p (p.map f) (dvd_refl _)
  have he : j.comp (algebraMap F (AdjoinRoot p)) =
      (algebraMap K (AdjoinRoot (p.map f))).comp f := by
    ext c
    exact AdjoinRoot.map_of f p (p.map f) (dvd_refl _) c
  have hs := hp.2.2.map j
  rw [Polynomial.map_map, he, ← Polynomial.map_map] at hs
  exact hs

/-- Transport of the Galois condition along a field isomorphism. -/
theorem IsGaloisPolynomial.map_equiv (hp : IsGaloisPolynomial p) (e : F ≃+* K) :
    IsGaloisPolynomial (p.map e.toRingHom) :=
  hp.map e.toRingHom ((MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mpr hp.1)

/-- The Galois condition is invariant under isomorphisms of coefficient fields. -/
theorem isGaloisPolynomial_map_equiv_iff (e : F ≃+* K) :
    IsGaloisPolynomial (p.map e.toRingHom) ↔ IsGaloisPolynomial p := by
  refine ⟨fun h => ?_, fun h => h.map_equiv e⟩
  have h' := h.map_equiv e.symm
  have he : e.symm.toRingHom.comp e.toRingHom = RingHom.id F :=
    RingHom.ext e.symm_apply_apply
  rw [Polynomial.map_map, he, Polynomial.map_id] at h'
  exact h'

/-- The Galois condition for a polynomial over the fraction field of a
domain is independent of the presentation of that field. -/
theorem isGaloisPolynomial_map_fractionRing_iff {A : Type*} [CommRing A]
    (F K : Type*) [Field F] [Field K] [Algebra A F] [Algebra A K]
    [IsFractionRing A F] [IsFractionRing A K] (q : A[X]) :
    IsGaloisPolynomial (q.map (algebraMap A F)) ↔
      IsGaloisPolynomial (q.map (algebraMap A K)) := by
  let e := IsLocalization.algEquiv (nonZeroDivisors A) F K
  have he : e.toRingEquiv.toRingHom.comp (algebraMap A F) = algebraMap A K :=
    RingHom.ext e.commutes
  rw [← isGaloisPolynomial_map_equiv_iff e.toRingEquiv, Polynomial.map_map, he]

end HilbertianFields
