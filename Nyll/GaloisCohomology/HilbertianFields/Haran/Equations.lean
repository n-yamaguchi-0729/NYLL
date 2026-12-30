/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.Basis
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Bivariate
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-!
# Absolutely irreducible bivariate equations

The first variable is the parameter. We use ordinary polynomial rings
for the one-parameter form of the geometric Hilbertianity criterion.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

universe u

variable {K : Type u} [Field K]

/-- A monic equation for testing rational root avoidance over the
affine line. The separability condition refers to the outer variable. -/
structure IsTestEquation (p : K[X][X]) : Prop where
  /-- The outer variable occurs monically. -/
  monic : p.Monic
  /-- Linear equations are excluded. -/
  degree : 2 ≤ p.natDegree
  /-- Absolute irreducibility. -/
  absolute : Irreducible (p.map (mapRingHom (algebraMap K (AlgebraicClosure K))))
  /-- Separability over the generic point. -/
  derivative_ne : derivative p ≠ 0

/-- Irreducibility over any algebraic extension of the constants. -/
theorem IsTestEquation.irreducible_map {p : K[X][X]} (hp : IsTestEquation p)
    (L : Type*) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    Irreducible (p.map (mapRingHom (algebraMap K L))) := by
  let j : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply irreducible_of_map_monic (hp.monic.map _) (i := mapRingHom j.toRingHom)
  rw [Polynomial.map_map, mapRingHom_comp, show j.toRingHom.comp (algebraMap K L) =
    algebraMap K (AlgebraicClosure K) from RingHom.ext j.commutes]
  exact hp.absolute

/-- Irreducibility over the ground ring. -/
theorem IsTestEquation.irreducible {p : K[X][X]} (hp : IsTestEquation p) :
    Irreducible p :=
  irreducible_of_map_monic hp.monic hp.absolute

/-- Writing a polynomial in one named parameter as an ordinary
bivariate polynomial preserves the test conditions. -/
theorem isTestEquation_of_absolute {p : Polynomial (MvPolynomial Unit K)}
    (hp : IsAbsoluteRootObstruction p) :
    IsTestEquation (p.map (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv.toRingHom) := by
  let L := AlgebraicClosure K
  let i := (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv
  let j := (MvPolynomial.uniqueAlgEquiv L Unit).toRingEquiv
  let f := algebraMap K L
  have he : (mapRingHom f).comp i.toRingHom = j.toRingHom.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change ((MvPolynomial.uniqueAlgEquiv K Unit (MvPolynomial.C r)).map f) =
        MvPolynomial.uniqueAlgEquiv L Unit (MvPolynomial.map f (MvPolynomial.C r))
      simp only [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C, map_C, MvPolynomial.map_C]
    · intro n
      change ((MvPolynomial.uniqueAlgEquiv K Unit (MvPolynomial.X n)).map f) =
        MvPolynomial.uniqueAlgEquiv L Unit (MvPolynomial.map f (MvPolynomial.X n))
      simp only [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X, map_X, MvPolynomial.map_X]
  refine ⟨hp.monic.map _, by rw [hp.monic.natDegree_map]; exact hp.degree, ?_, ?_⟩
  · rw [Polynomial.map_map, he, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (mapEquiv j)).mpr hp.absolute
  · rw [derivative_map]
    exact (Polynomial.map_ne_zero_iff i.injective).mpr hp.derivative_ne

end HilbertianFields.Haran
