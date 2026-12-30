/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Basis
public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Absolutely irreducible equations as obstructions

The unknown is separated from the parameters, so absolute irreducibility
is tested in the polynomial ring over the algebraic closure. Monicity
ensures that the degree in the unknown is unchanged.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Filter

variable {K ι : Type*} [Field K]

/-- A monic absolutely irreducible equation of degree at least two in
the unknown, separable in that variable. -/
structure IsAbsoluteRootObstruction (p : Polynomial (MvPolynomial ι K)) : Prop where
  /-- The unknown occurs monically. -/
  monic : p.Monic
  /-- A linear equation cannot be an obstruction. -/
  degree : 2 ≤ p.natDegree
  /-- Irreducibility persists over the algebraic closure. -/
  absolute : Irreducible (p.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K))))
  /-- The generic polynomial is separable in the unknown. -/
  derivative_ne : derivative p ≠ 0

/-- A monic factorization would still be a factorization of the same
degrees after extending the constants. -/
theorem irreducible_of_map_monic {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {p : R[X]} (hm : p.Monic) {i : R →+* S}
    (h : Irreducible (p.map i)) : Irreducible p := by
  apply hm.irreducible_iff_natDegree.mpr
  obtain ⟨hn, hf⟩ := (hm.map i).irreducible_iff_natDegree.mp h
  refine ⟨fun he => hn (by rw [he, Polynomial.map_one]), ?_⟩
  intro f g hfm hgm he
  simpa only [hfm.natDegree_map, hgm.natDegree_map] using
    hf _ _ (hfm.map i) (hgm.map i) (by rw [← Polynomial.map_mul, he])

variable {p : Polynomial (MvPolynomial ι K)}

/-- Absolute obstructions are irreducible over the ground ring. -/
theorem IsAbsoluteRootObstruction.irreducible (h : IsAbsoluteRootObstruction p) :
    Irreducible p :=
  irreducible_of_map_monic h.monic h.absolute

/-- Avoidance of the rational roots of any one absolute obstruction
is a Hilbert filter condition. -/
theorem IsAbsoluteRootObstruction.eventually (h : IsAbsoluteRootObstruction p) :
    ∀ᶠ a in hilbertFilter K ι, ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 := by
  apply eventually_eval₂_ne_zero_of_no_root
    ((generic_separable_iff_derivative_ne_zero _ h.monic h.irreducible).mpr h.derivative_ne)
  intro r
  rw [← eval_map_algebraMap]
  exact eval_ne_zero_of_irreducible
    (h.monic.irreducible_iff_irreducible_map_fraction_map.mp h.irreducible)
    (by rw [h.monic.natDegree_map]; have := h.degree; omega) r

end HilbertianFields
