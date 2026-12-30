/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.RootTest
public import Nyll.GaloisCohomology.HilbertianFields.IntegralSpecialization.Scaling
import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.ScaleRoots
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Monic root obstructions

An element separable over the rational function field but outside it
gives a monic irreducible equation of degree at least two over the
parameter ring. Clearing denominators and scaling the root by the
leading coefficient preserves separability and irreducibility.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Monic normalization preserves irreducibility over a field. -/
theorem irreducible_integralNormalization {p : K[X]} (hp : Irreducible p) :
    Irreducible p.integralNormalization := by
  have hc := leadingCoeff_ne_zero.mpr hp.ne_zero
  have hu := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  apply (associated_mul_unit_left _ _ hu).irreducible_iff.mp
  rw [integralNormalization_mul_C_leadingCoeff]
  exact (irreducible_scaleRoots_iff p hc).mpr hp

/-- A nonrational separable element produces a root in the ambient field
of a monic, generically separable, irreducible equation over the parameter
ring with degree at least two. -/
theorem exists_monic_root_obstruction {x : ι → E} (hx : AlgebraicIndependent K x)
    {b : E} (hb : IsSeparable (adjoin K (Set.range x)) b) (hn : b ∉ adjoin K (Set.range x)) :
    ∃ (p : Polynomial (MvPolynomial ι K)) (y : E), p.Monic ∧ 2 ≤ p.natDegree ∧
      Irreducible p ∧ derivative p ≠ 0 ∧ eval₂ (MvPolynomial.aeval x).toRingHom y p = 0 := by
  obtain ⟨p, hp, he⟩ := exists_root_obstruction hx hb hn
  let f := IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial ι K)) p
  let j := algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  have hj : Function.Injective j := IsFractionRing.injective _ _
  have hi : Irreducible (f.map j) := hp.clear.1
  have hpos : 0 < f.natDegree := (natDegree_map_eq_of_injective hj f) ▸ hi.natDegree_pos
  have hd : f.natDegree ≠ 1 := hp.clear.2.2
  have hm := monic_integralNormalization (ne_zero_of_natDegree_gt hpos)
  have hmap := integralNormalization_map j f ((map_ne_zero_iff j hj).mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hpos)))
  have hi' : Irreducible (f.integralNormalization.map j) := by
    rw [← hmap]
    exact irreducible_integralNormalization hi
  have hs : (f.integralNormalization.map j).Separable := by
    rw [← hmap]
    exact IntegralSpecialization.separable_integralNormalization hp.clear.2.1
  refine ⟨f.integralNormalization, (MvPolynomial.aeval x) f.leadingCoeff * b, hm, ?_,
    hm.irreducible_iff_irreducible_map_fraction_map.mpr hi', ?_, ?_⟩
  · rw [natDegree_integralNormalization]
    omega
  · rw [separable_iff_derivative_ne_zero hi', derivative_map, Polynomial.map_ne_zero_iff hj] at hs
    exact hs
  · exact (integralNormalization_eval₂_leadingCoeff_mul hpos
      (MvPolynomial.aeval x).toRingHom b).trans (mul_eq_zero_of_right _ he)

end HilbertianFields
