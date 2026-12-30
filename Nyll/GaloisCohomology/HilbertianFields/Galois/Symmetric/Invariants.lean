/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.Realization
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-!
# Galois realization from polynomial invariants

Suppose a finite group acts faithfully on a domain with invariant ring
a polynomial ring over a Hilbertian field. Passing to fraction fields
gives a finite Galois extension of a rational function field. Hilbert
specialization then realizes the given group over the ground field.
-/

@[expose] public section

namespace HilbertianFields

variable {K : Type*} [Field K]

/-- A finite group with a faithful action on a domain whose invariant
ring is polynomial over a Hilbertian field occurs as a Galois group
over that field. The domain itself need not be a polynomial ring. -/
theorem IsHilbertian.exists_galoisExtension_of_polynomial_invariants (hK : IsHilbertian K)
    (G : Type*) [Group G] [Finite G] {A : Type*} [CommRing A]
    (B : Type*) [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    [MulSemiringAction G B] [IsGaloisGroup G A B]
    {ι : Type} [Finite ι] (e : MvPolynomial ι K ≃+* A)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* G) := by
  let R := MvPolynomial ι K
  let : Algebra R B := ((algebraMap A B).comp e.toRingHom).toAlgebra
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    ((FaithfulSMul.algebraMap_injective A B).comp e.injective)
  have : IsGaloisGroup G R B :=
    IsGaloisGroup.of_ringEquiv G A R B e.symm fun a ↦
      congrArg (algebraMap A B) (e.apply_symm_apply a)
  let F := FractionRing R
  let E := FractionRing B
  let : Algebra F E := FractionRing.liftAlgebra R E
  let : MulSemiringAction G E := IsFractionRing.mulSemiringAction G B E
  have : IsGaloisGroup G F E := IsGaloisGroup.to_isFractionRing G R B F E
  have : FiniteDimensional F E := IsGaloisGroup.finiteDimensional G F E
  have : IsGalois F E := IsGaloisGroup.isGalois G F E
  obtain ⟨L, hL, hGal, ⟨a⟩⟩ := hK.exists_galoisExtension ι E Ω
  exact ⟨L, hL, hGal, ⟨((IsGaloisGroup.mulEquivAlgEquiv G F E).trans a).symm⟩⟩

end HilbertianFields
