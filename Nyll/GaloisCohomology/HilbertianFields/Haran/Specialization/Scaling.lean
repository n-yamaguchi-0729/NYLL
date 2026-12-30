/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Equations
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.ScaleRoots

/-!
# Scaling an absolute test equation

Scaling every root by a nonzero polynomial in the parameter preserves
the test conditions. At a zero of the scaling factor the specialized
equation is a reducible power.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

variable {K : Type*} [Field K] {g : K[X][X]}

/-- Scaling by a nonzero ground-field polynomial preserves the conditions
on a monic absolutely irreducible separable test equation. -/
theorem IsTestEquation.scaleRoots (hg : IsTestEquation g) {q : K[X]} (hq : q ≠ 0) :
    IsTestEquation (g.scaleRoots q) := by
  have hm := (monic_scaleRoots_iff q).mpr hg.monic
  have ha : Irreducible ((g.scaleRoots q).map (mapRingHom
      (algebraMap K (AlgebraicClosure K)))) := by
    let L := AlgebraicClosure K
    let f := mapRingHom (algebraMap K L)
    let j := algebraMap L[X] (FractionRing L[X])
    have hf : Function.Injective f := Polynomial.map_injective _ (algebraMap K L).injective
    have hi : Function.Injective (j.comp f) := (IsFractionRing.injective _ _).comp hf
    suffices h : Irreducible (((g.scaleRoots q).map f).map j) from
      (hm.map f).irreducible_iff_irreducible_map_fraction_map.mpr h
    rw [Polynomial.map_map, irreducible_map_scaleRoots_iff hg.monic hg.degree]
    refine ⟨(map_ne_zero_iff _ hi).mpr hq, ?_⟩
    rw [← Polynomial.map_map]
    exact (hg.monic.map f).irreducible_iff_irreducible_map_fraction_map.mp hg.absolute
  refine ⟨hm, by rw [natDegree_scaleRoots]; exact hg.degree, ha, ?_⟩
  let F := FractionRing K[X]
  let j := algebraMap K[X] F
  apply (generic_separable_iff_derivative_ne_zero F hm (irreducible_of_map_monic hm ha)).mp
  rw [map_scaleRoots _ _ _ (by rw [hg.monic.leadingCoeff, map_one]; exact one_ne_zero)]
  exact separable_scaleRoots (hg.monic.map j)
    (hg.monic.irreducible_iff_irreducible_map_fraction_map.mp hg.irreducible)
    ((generic_separable_iff_derivative_ne_zero F hg.monic hg.irreducible).mpr hg.derivative_ne)
    ((map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr hq)

/-- Irreducibility of the scaled equation over an extension of constants
is equivalent to avoidance of the excluded points together with
irreducibility of the original equation. -/
theorem IsTestEquation.irreducible_scaleRoots_specialization_iff
    (hg : IsTestEquation g) (L : Type*) [Field L] [Algebra K L] (q : K[X]) (a : K) :
    Irreducible ((g.scaleRoots q).map ((algebraMap K L).comp (evalRingHom a))) ↔
      q.eval a ≠ 0 ∧ Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) := by
  rw [irreducible_map_scaleRoots_iff hg.monic hg.degree, RingHom.comp_apply,
    map_ne_zero_iff _ (algebraMap K L).injective, coe_evalRingHom]

end HilbertianFields.Haran
