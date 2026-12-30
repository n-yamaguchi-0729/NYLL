/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Specialization.Scaling
public import Nyll.GaloisCohomology.HilbertianFields.Haran.GaloisPolynomial.RootField

/-!
# Scaling the roots of a Galois equation

Multiplying a generator by a nonzero element of its ground field leaves
its root field unchanged. Thus scaling used to exclude exceptional
parameters preserves the Galois condition.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial IntermediateField

/-- Scaling the roots by a nonzero scalar preserves the Galois property. -/
theorem isGaloisPolynomial_scaleRoots {F : Type*} [Field F] {p : F[X]}
    (hp : IsGaloisPolynomial p) {r : F} (hr : r ≠ 0) :
    IsGaloisPolynomial (p.scaleRoots r) := by
  have : Fact (Irreducible p) := ⟨hp.1⟩
  have hx : aeval (AdjoinRoot.root p) p = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hy : aeval (AdjoinRoot.root p * algebraMap F (AdjoinRoot p) r) (p.scaleRoots r) = 0 := by
    rw [mul_comm]
    exact scaleRoots_aeval_eq_zero hx
  have hi := (irreducible_scaleRoots_iff p hr).mpr hp.1
  rw [isGaloisPolynomial_iff_isGalois_adjoin hi hy, adjoin_simple_mul_algebraMap _ _ hr]
  exact (isGaloisPolynomial_iff_isGalois_adjoin hp.1 hx).mp hp

/-- The Galois condition over the rational function field survives scaling
by a nonzero polynomial in the parameter. -/
theorem isGaloisPolynomial_scaleRoots_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {g : K[X][X]} (hm : g.Monic)
    (hgal : IsGaloisPolynomial ((g.map (mapRingHom (algebraMap K L))).map
      (algebraMap L[X] (FractionRing L[X])))) {q : K[X]} (hq : q ≠ 0) :
    IsGaloisPolynomial (((g.scaleRoots q).map (mapRingHom (algebraMap K L))).map
      (algebraMap L[X] (FractionRing L[X]))) := by
  let j := (algebraMap L[X] (FractionRing L[X])).comp (mapRingHom (algebraMap K L))
  have hj : Function.Injective j := (IsFractionRing.injective _ _).comp
    (Polynomial.map_injective _ (algebraMap K L).injective)
  rw [Polynomial.map_map] at hgal ⊢
  rw [map_scaleRoots _ _ _ (by rw [hm.leadingCoeff, map_one]; exact one_ne_zero)]
  exact isGaloisPolynomial_scaleRoots hgal ((map_ne_zero_iff j hj).mpr hq)

end HilbertianFields.Haran
