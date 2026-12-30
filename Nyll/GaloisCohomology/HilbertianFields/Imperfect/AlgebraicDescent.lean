/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Factors
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Irreducible specialization from relative algebraic closedness

A monic factor of a polynomial over the ground field has algebraic
coefficients. If every such coefficient descends, irreducibility persists
even for inseparable polynomials.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField Filter

variable {K E ι I : Type*} [Field K] [Field E] [Algebra K E]

/-- Relative algebraic closedness preserves irreducibility without a
separability hypothesis. -/
theorem irreducible_map_of_algebraicClosure
    (h : ∀ z : E, IsAlgebraic K z → z ∈ Set.range (algebraMap K E))
    {p : K[X]} (hi : Irreducible p) : Irreducible (p.map (algebraMap K E)) := by
  have hu : ¬ IsUnit (p.map (algebraMap K E)) := by
    rw [isUnit_iff_degree_eq_zero, degree_map]
    exact (degree_pos_of_irreducible hi).ne'
  rw [irreducible_iff_lt_natDegree_lt (Polynomial.map_ne_zero hi.ne_zero) hu, natDegree_map]
  intro q hq hdeg hd
  have hd' : q ∣ (p * C p.leadingCoeff⁻¹).map (algebraMap K E) := by
    rw [Polynomial.map_mul]
    exact dvd_mul_of_dvd_left hd _
  have hl : q ∈ lifts (algebraMap K E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    exact h _ (isIntegral_coeff_of_dvd _ _ (monic_mul_leadingCoeff_inv hi.ne_zero)
      hq hd' n).isAlgebraic
  obtain ⟨r, hr, hrd, hrm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  rw [← hr, map_dvd_map'] at hd
  exact (irreducible_iff_lt_natDegree_lt hi.ne_zero hi.not_isUnit).mp hi r hrm
    (hrd.symm ▸ hdeg) hd

/-- An independent tuple generating a relatively algebraically closed
field preserves arbitrary irreducibility. -/
theorem irreducible_aeval_of_algebraicClosure {x : ι → E}
    (hx : AlgebraicIndependent K x)
    (hc : ∀ z : E, IsAlgebraic (adjoin K (Set.range x)) z → z ∈ adjoin K (Set.range x))
    {p : Polynomial (MvPolynomial ι K)}
    (hi : Irreducible (p.map (algebraMap _ (FractionRing (MvPolynomial ι K))))) :
    Irreducible (p.map (MvPolynomial.aeval x).toRingHom) := by
  let e := hx.aevalEquivField.toRingEquiv
  let A := adjoin K (Set.range x)
  have he : (MvPolynomial.aeval x (R := K)).toRingHom =
      (algebraMap A E).comp (e.toRingHom.comp (algebraMap _ (FractionRing (MvPolynomial ι K)))) :=
    RingHom.ext fun a ↦ (hx.aevalEquivField_algebraMap_apply_coe a).symm
  rw [he, ← Polynomial.map_map, ← Polynomial.map_map]
  exact irreducible_map_of_algebraicClosure
    (fun z hz ↦ ⟨⟨z, hc z hz⟩, rfl⟩)
    ((MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).mpr hi)

/-- A generic point generating a relatively algebraically closed field
in an ultrapower eventually meets any Hilbert set. -/
theorem eventually_mem_hilbertSet_of_algebraicClosure {D : Ultrafilter I} {x : I → ι → K}
    (hx : AlgebraicIndependent K (germTuple D x))
    (hc : ∀ z : Germ D.toFilter K, IsAlgebraic (adjoin K (Set.range (germTuple D x))) z →
      z ∈ adjoin K (Set.range (germTuple D x)))
    {s : Finset (Polynomial (MvPolynomial ι K))} {q : MvPolynomial ι K} (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι K))))) :
    ∀ᶠ i in D.toFilter, x i ∈ hilbertSet s q := by
  refine ((algebraicIndependent_germTuple_iff D x).mp hx q hq).and
    (s.eventually_all.mpr fun p hp ↦ ?_)
  refine eventually_irreducible_of_coeff _ _ ?_ p.natDegree (fun _ ↦ natDegree_map_le)
    (irreducible_aeval_of_algebraicClosure hx hc (hs p hp))
  intro n
  simp only [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_germTuple]

end HilbertianFields
