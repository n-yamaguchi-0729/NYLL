/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.Obstruction

/-!
# Encoding the exceptional locus by an absolute equation

Scale the roots of a universal quadratic by the polynomial to be
avoided. Its generic irreducibility survives every constant extension,
and it acquires zero as a rational root on the excluded hypersurface.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K ι : Type*} [Field K] {q : MvPolynomial ι K}

/-- The scaled quadratic is an absolute obstruction, also in
characteristic two. -/
theorem isAbsoluteRootObstruction_quadratic (i : ι) (hq : q ≠ 0) :
    IsAbsoluteRootObstruction ((quadraticFamily (MvPolynomial.X i)).scaleRoots q) := by
  let p := quadraticFamily (MvPolynomial.X (R := K) i)
  have hm : p.Monic := quadraticFamily_monic _
  have hd : 2 ≤ p.natDegree := (quadraticFamily_natDegree _).ge
  have hm' := (monic_scaleRoots_iff q).mpr hm
  let j := algebraMap (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
  have hi : Irreducible (p.map j) := quadraticFamily_irreducible K ι i
  have hs : (p.map j).Separable := by
    rw [show p = quadraticFamily (MvPolynomial.X (R := K) i) from rfl,
      quadraticFamily_map] at hi ⊢
    exact quadraticFamily_separable hi
  have hn : j q ≠ 0 := (map_ne_zero_iff j (IsFractionRing.injective _ _)).mpr hq
  refine ⟨hm', by rw [natDegree_scaleRoots]; exact hd, ?_, ?_⟩
  · let L := AlgebraicClosure K
    let f := MvPolynomial.map (σ := ι) (algebraMap K L)
    let g := algebraMap (MvPolynomial ι L) (FractionRing (MvPolynomial ι L))
    have hinj : Function.Injective (g.comp f) := (IsFractionRing.injective _ _).comp
      (MvPolynomial.map_injective _ (algebraMap K L).injective)
    suffices h : Irreducible (((p.scaleRoots q).map f).map g) from
      (hm'.map f).irreducible_iff_irreducible_map_fraction_map.mpr h
    rw [Polynomial.map_map, irreducible_map_scaleRoots_iff hm hd]
    refine ⟨(map_ne_zero_iff _ hinj).mpr hq, ?_⟩
    rw [← Polynomial.map_map]
    simp only [p, f, quadraticFamily_map, MvPolynomial.map_X]
    simpa only [quadraticFamily_map] using quadraticFamily_irreducible L ι i
  · have hi' := hm'.irreducible_iff_irreducible_map_fraction_map.mpr
      ((irreducible_map_scaleRoots_iff hm hd q j).mpr ⟨hn, hi⟩)
    apply (generic_separable_iff_derivative_ne_zero (FractionRing (MvPolynomial ι K)) hm' hi').mp
    rw [map_scaleRoots _ _ _ (by rw [hm.leadingCoeff, map_one]; exact one_ne_zero)]
    exact separable_scaleRoots (hm.map _) hi hs hn

/-- Avoiding the roots of the scaled quadratic automatically avoids
the specified hypersurface. -/
theorem eval_ne_zero_of_avoid_scaled_quadratic (i : ι) (a : ι → K)
    (h : ∀ b : K, eval₂ (MvPolynomial.eval a) b
      ((quadraticFamily (MvPolynomial.X i)).scaleRoots q) ≠ 0) :
    MvPolynomial.eval a q ≠ 0 := by
  intro ha
  apply h 0
  rw [eval₂_eq_eval_map, map_scaleRoots _ _ _
    (by rw [(quadraticFamily_monic _).leadingCoeff, map_one]; exact one_ne_zero),
    ha, scaleRoots_zero, quadraticFamily_map, (quadraticFamily_monic _).leadingCoeff,
    one_smul, quadraticFamily_natDegree, eval_pow, eval_X, zero_pow (by decide)]

end HilbertianFields
