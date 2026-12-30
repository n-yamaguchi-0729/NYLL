/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.CommonRoot
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.GermProjection
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Stability
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Absolute irreducibility from a root at independent germs

A monic irreducible polynomial family with a ground-field germ as a
root at an algebraically independent tuple stays irreducible under
every extension of constants. For a putative factorization, the
factor vanishing at the mapped root projects back to a monic equation
of the same degree, which must be at least the original degree.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {ι I K : Type*} [Field K]

/-- A monic irreducible polynomial admitting a root at independent
ground-field germs remains irreducible over the polynomial ring after
an arbitrary extension of the constant field. -/
theorem irreducible_map_of_germ_root (L : Type*) [Field L] [Algebra K L]
    {D : Ultrafilter I} {x : ι → Germ D.toFilter K} (hx : AlgebraicIndependent K x)
    {p : Polynomial (MvPolynomial ι K)} (hm : p.Monic) (hi : Irreducible p)
    {b : Germ D.toFilter K} (hb : eval₂ (MvPolynomial.aeval x).toRingHom b p = 0) :
    Irreducible (p.map (MvPolynomial.map (algebraMap K L))) := by
  let j := germMap (K := K) (E := L) D
  let f := MvPolynomial.map (σ := ι) (algebraMap K L)
  let g := (MvPolynomial.aeval (j ∘ x) (R := L)).toRingHom
  have he : eval₂ g (j b) (p.map f) = 0 :=
    (eval₂_germMap_map L p x b).trans ((congrArg j hb).trans (map_zero j))
  have hmin (q : Polynomial (MvPolynomial ι L)) (hq : q.Monic)
      (hr : eval₂ g (j b) q = 0) : p.natDegree ≤ q.natDegree := by
    obtain ⟨r, hm', hd, hr'⟩ := exists_monic_equation_of_germMap_root
      (x := x) (b := b) hq hr
    rw [← hd]
    exact natDegree_le_of_common_root (algebraicIndependent_iff_injective_aeval.mp hx)
      hm hi hm'.ne_zero hb hr'
  refine (hm.map f).irreducible_iff_natDegree.mpr ⟨?_, ?_⟩
  · intro h
    rw [h, eval₂_one] at he
    exact one_ne_zero he
  intro q r hq hr hqr
  have hd := congrArg natDegree hqr
  rw [hq.natDegree_mul hr, hm.natDegree_map] at hd
  rw [← hqr, eval₂_mul] at he
  rcases mul_eq_zero.mp he with h | h
  · have := hmin q hq h
    omega
  · have := hmin r hr h
    omega

/-- The generic polynomial is irreducible over the rational function
field after every extension of the constants. -/
theorem irreducible_genericPolynomial_map_of_germ_root (L : Type*) [Field L] [Algebra K L]
    {D : Ultrafilter I} {x : ι → Germ D.toFilter K} (hx : AlgebraicIndependent K x)
    {p : Polynomial (MvPolynomial ι K)} (hm : p.Monic) (hi : Irreducible p)
    {b : Germ D.toFilter K} (hb : eval₂ (MvPolynomial.aeval x).toRingHom b p = 0) :
    Irreducible (genericPolynomial (p.map (MvPolynomial.map (algebraMap K L)))) :=
  (hm.map _).irreducible_iff_irreducible_map_fraction_map.mp
    (irreducible_map_of_germ_root L hx hm hi hb)

end HilbertianFields
