/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Extension
public import Nyll.GaloisCohomology.HilbertianFields.PolynomialRing.Hilbertian

/-!
# Polynomial specializations in function fields

The coefficients may lie in an arbitrary finitely generated field over
the base. Every chosen transcendental element gives a polynomial ring
of allowed values for each coordinate.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- An entire polynomial ring is available for specialization over a
rational function field. -/
theorem isHilbertianOver_polynomial (K : Type*) [Field K] :
    IsHilbertianOver K[X] (RatFunc K) :=
  fun _ _ => exists_polynomial_mem_hilbertSet K

/-- Specialize in polynomial expressions in one fixed transcendental
element of a finitely generated field extension. -/
theorem exists_polynomial_specialization_of_transcendental [Algebra.EssFiniteType K L]
    {t : L} (ht : Transcendental K t) {ι : Type} [Finite ι]
    (s : Finset (Polynomial (MvPolynomial ι L))) (q : MvPolynomial ι L) (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι L)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι L)))).Separable) :
    ∃ a : ι → K[X], (aeval t ∘ a) ∈ hilbertSet s q := by
  let f := aeval (R := K) t
  have hi : Function.Injective f := transcendental_iff_injective.mp ht
  let i := RatFunc.liftAlgHom f (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi)
  let : Algebra K[X] L := f.toRingHom.toAlgebra
  let : Algebra (RatFunc K) L := i.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) L :=
    IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  have : IsScalarTower K[X] (RatFunc K) L := by
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    have h := RatFunc.liftAlgHom_apply_div' f
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hi) a 1
    rw [map_one, map_one, div_one, map_one, div_one] at h
    exact h.symm
  have : Algebra.EssFiniteType (RatFunc K) L := Algebra.EssFiniteType.of_comp K _ _
  exact (isHilbertianOver_polynomial K).finiteType (L := L) ι s q hq hs

/-- Every finitely generated transcendental extension of any field is
Hilbertian (Fried–Jarden, Theorem 14.4.2). -/
theorem isHilbertian_of_transcendental (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra.EssFiniteType K L] [Algebra.Transcendental K L] : IsHilbertian L := by
  obtain ⟨t, ht⟩ := Algebra.Transcendental.transcendental (R := K) (A := L)
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := exists_polynomial_specialization_of_transcendental ht s q hq hs
  exact ⟨_, ha⟩

end HilbertianFields
