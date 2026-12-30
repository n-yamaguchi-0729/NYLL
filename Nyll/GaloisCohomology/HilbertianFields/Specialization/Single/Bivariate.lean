/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Basis
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The classical one-parameter irreducibility test

Use the ordinary polynomial ring for the parameter. The inner variable
is specialized to a field element and the outer variable remains free.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K : Type*} [Field K]

/-- Specialization of a polynomial in one named variable agrees with
ordinary evaluation after the canonical equivalence. -/
theorem evalRingHom_comp_uniqueAlgEquiv (a : Unit → K) :
    (evalRingHom (a ())).comp (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv.toRingHom =
      MvPolynomial.eval a := by
  apply RingHom.ext
  intro p
  have h := MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id K) (f := p) (a := a)
  rw [MvPolynomial.eval₂_id, Polynomial.eval₂_id] at h
  exact h

/-- In one parameter the basis can be given directly with bivariate
polynomials in nested ordinary polynomial rings. -/
theorem hilbertFilter_hasBasis_bivariate (K : Type*) [Field K] :
    (hilbertFilter K Unit).HasBasis
      (fun p : K[X][X] ↦ p.Monic ∧ 2 ≤ p.natDegree ∧ Irreducible p ∧ derivative p ≠ 0)
      (fun p ↦ {a | Irreducible (p.map (evalRingHom (a ())))}) := by
  let e := (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv
  have he : Function.Injective e.toRingHom := e.injective
  apply Filter.hasBasis_iff.mpr
  intro t
  rw [(hilbertFilter_hasBasis_single K Unit).mem_iff, (mapEquiv e).surjective.exists]
  apply exists_congr
  intro p
  rw [MulEquiv.irreducible_iff (mapEquiv e), mapEquiv_apply, ← RingEquiv.toRingHom_eq_coe,
    ← he.monic_map_iff, natDegree_map_eq_of_injective he, derivative_map,
    Polynomial.map_ne_zero_iff he]
  simp only [Polynomial.map_map, e, evalRingHom_comp_uniqueAlgEquiv]

/-- A field is Hilbertian exactly when every monic irreducible bivariate
polynomial of outer degree at least two with nonzero outer derivative
remains irreducible at some specialization of the parameter. -/
theorem isHilbertian_iff_single :
    IsHilbertian K ↔ ∀ p : K[X][X], p.Monic → 2 ≤ p.natDegree →
      Irreducible p → derivative p ≠ 0 → ∃ a : K, Irreducible (p.map (evalRingHom a)) := by
  rw [isHilbertian_iff_one_parameter, (hilbertFilter_hasBasis_bivariate K).neBot_iff]
  constructor
  · intro h p hm hd hi hs
    obtain ⟨a, ha⟩ := h (i := p) ⟨hm, hd, hi, hs⟩
    exact ⟨a (), ha⟩
  rintro h p ⟨hm, hd, hi, hs⟩
  obtain ⟨a, ha⟩ := h p hm hd hi hs
  exact ⟨fun _ ↦ a, ha⟩

/-- The same criterion expressed by generic irreducibility and
separability over the rational function field. -/
theorem isHilbertian_iff_single_ratFunc :
    IsHilbertian K ↔ ∀ p : K[X][X], p.Monic → 2 ≤ p.natDegree →
      Irreducible (p.map (algebraMap K[X] (RatFunc K))) →
      (p.map (algebraMap K[X] (RatFunc K))).Separable →
        ∃ a : K, Irreducible (p.map (evalRingHom a)) := by
  rw [isHilbertian_iff_single]
  constructor
  · intro h p hm hd hi hs
    have hi' := hm.irreducible_iff_irreducible_map_fraction_map.mpr hi
    exact h p hm hd hi' ((generic_separable_iff_derivative_ne_zero _ hm hi').mp hs)
  intro h p hm hd hi hs
  exact h p hm hd (hm.irreducible_iff_irreducible_map_fraction_map.mp hi)
    ((generic_separable_iff_derivative_ne_zero _ hm hi).mpr hs)

end HilbertianFields
