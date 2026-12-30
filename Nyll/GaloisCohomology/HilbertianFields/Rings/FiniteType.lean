/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Polynomial
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.FiniteType
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Hilbertian domains of finite type

Fried–Jarden, Proposition 14.4.1. In positive characteristic an infinite
domain of finite type over the prime ring contains a transcendental
element. In characteristic zero the integers themselves suffice.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {R L : Type*} [CommRing R] [Field L] [Algebra R L] [IsFractionRing R L]

/-- If the fraction field is a finitely generated transcendental
extension of a field in the ring, every separable Hilbert set meets
the ring. -/
theorem isHilbertianOver_of_transcendental (K : Type*) [Field K] [Algebra K R]
    [Algebra K L] [IsScalarTower K R L] [Algebra.EssFiniteType K L]
    [Algebra.Transcendental K L] : IsHilbertianOver R L := by
  have : Algebra.Transcendental K R :=
    Algebra.transcendental_iff_not_isAlgebraic.mpr fun h =>
      (Algebra.transcendental_iff_not_isAlgebraic.mp
        (inferInstance : Algebra.Transcendental K L)) ((IsFractionRing.isAlgebraic_iff' K R L).mp h)
  obtain ⟨t, ht⟩ := Algebra.Transcendental.transcendental (R := K) (A := R)
  have ht' := (transcendental_algebraMap_iff (IsFractionRing.injective R L)).mpr ht
  intro ι _ s q hq hs
  obtain ⟨a, ha⟩ := exists_polynomial_specialization_of_transcendental ht' s q hq hs
  refine ⟨aeval t ∘ a, ?_⟩
  simpa only [Function.comp_def, aeval_algebraMap_apply] using ha

/-- A domain essentially of finite type over a field is Hilbertian
provided it has positive transcendence degree. -/
theorem isHilbertianRing_of_transcendental (K R : Type*) [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.EssFiniteType K R] [Algebra.Transcendental K R] :
    IsHilbertianRing R := by
  let F := FractionRing R
  have : Algebra.EssFiniteType R F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors R)
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.comp K R F
  have : Algebra.Transcendental K F :=
    Algebra.transcendental_iff_not_isAlgebraic.mpr fun h =>
      (Algebra.transcendental_iff_not_isAlgebraic.mp
        (inferInstance : Algebra.Transcendental K R))
        ((IsFractionRing.isAlgebraic_iff' K R F).mpr h)
  exact isHilbertianOver_of_transcendental (L := F) K

/-- Every separable Hilbert set over the fraction field of a
characteristic-zero domain essentially of finite type over the integers
admits parameters from the domain. -/
theorem isHilbertianOver_of_charZero [CharZero L] [Algebra.EssFiniteType ℤ R] :
    IsHilbertianOver R L := by
  have : Algebra.EssFiniteType R L :=
    Algebra.EssFiniteType.of_isLocalization L (nonZeroDivisors R)
  have : Algebra.EssFiniteType ℤ L := Algebra.EssFiniteType.comp ℤ R L
  have : Algebra.EssFiniteType ℚ L := Algebra.EssFiniteType.of_comp ℤ ℚ L
  exact (isHilbertianOver_int_rat.finiteType (L := L)).overring R

/-- Characteristic-zero domains essentially of finite type over the
integers admit simultaneous integral specializations. -/
theorem isHilbertianRing_of_charZero (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [Algebra.EssFiniteType ℤ R] : IsHilbertianRing R :=
  isHilbertianOver_of_charZero (L := FractionRing R)

/-- An infinite field essentially of finite type over a finite field
is necessarily transcendental over it. -/
theorem transcendental_of_infinite (K L : Type*) [Field K] [Finite K] [Field L]
    [Algebra K L] [Algebra.EssFiniteType K L] [Infinite L] : Algebra.Transcendental K L := by
  apply Algebra.transcendental_iff_not_isAlgebraic.mpr
  intro h
  have : Module.Finite K L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact (inferInstance : Infinite L).not_finite (Module.finite_of_finite K)

/-- Every infinite domain essentially of finite type over its prime
ring is Hilbertian, in either characteristic. -/
theorem isHilbertianRing_of_essFiniteType (R : Type*) [CommRing R] [IsDomain R]
    [Algebra.EssFiniteType ℤ R] [Infinite R] : IsHilbertianRing R := by
  obtain ⟨p, hp⟩ := CharP.exists R
  by_cases h : p = 0
  · subst p
    have := CharP.charP_to_charZero R
    exact isHilbertianRing_of_charZero R
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero R h⟩
  let : Algebra (ZMod p) R := ZMod.algebra R p
  let F := FractionRing R
  have : Infinite F := Infinite.of_injective _ (IsFractionRing.injective R F)
  have : Algebra.EssFiniteType R F :=
    Algebra.EssFiniteType.of_isLocalization F (nonZeroDivisors R)
  have : Algebra.EssFiniteType (ZMod p) R := Algebra.EssFiniteType.of_comp ℤ _ R
  have : Algebra.EssFiniteType (ZMod p) F := Algebra.EssFiniteType.comp _ R F
  have := transcendental_of_infinite (ZMod p) F
  exact isHilbertianOver_of_transcendental (L := F) (ZMod p)

/-- An infinite finitely generated field is Hilbertian. In positive
characteristic this follows by viewing it as a function field over its
finite prime field. -/
theorem isHilbertian_iff_infinite_of_fg (E : Type*) [Field E] [Field.FG E] :
    IsHilbertian E ↔ Infinite E := by
  refine ⟨IsHilbertian.infinite, fun _ => ?_⟩
  obtain ⟨p, hp⟩ := CharP.exists E
  by_cases h : p = 0
  · subst p
    have := CharP.charP_to_charZero E
    exact isHilbertian_of_fg E
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero E h⟩
  let : Algebra (ZMod p) E := ZMod.algebra E p
  have := essFiniteType_of_fg (ZMod p) E
  have := transcendental_of_infinite (ZMod p) E
  exact isHilbertian_of_transcendental (ZMod p) E

end HilbertianFields
