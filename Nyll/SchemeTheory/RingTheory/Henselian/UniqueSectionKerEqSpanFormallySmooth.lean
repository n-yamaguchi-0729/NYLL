/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.UniqueSectionKerEqSpanFormallyUnramified
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Henselian Local Ring exists Unique section and ker eq span of formally Smooth of formally
Unramified
-/

@[expose] public section

section ProofImplementation

universe u v

namespace HenselianLocalRing

open _root_.AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.LocalizedHenselianSection
open _root_.IsLocalRing _root_.Polynomial


theorem existsUnique_section_and_ker_eq_span_of_formallySmooth_of_formallyUnramified
    {A : Type u} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
    {S : Type v} [CommRing S] [IsLocalRing S]
    (φ : Polynomial A →+* S) (hφs : φ.FormallySmooth) (hφu : φ.FormallyUnramified) (hφf :
      φ.EssFiniteType)
    (χ₀ : S →+* ResidueField A) (hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
    (hχ₀C : ∀ a : A, χ₀ (φ (Polynomial.C a)) = IsLocalRing.residue A a) (hχ₀t : χ₀ (φ Polynomial.X)
      = 0) :
    (∀ c : A, IsLocalRing.residue A c = 0 →
      ∃! χ : S →+* A, (∀ a : A, χ (φ (Polynomial.C a)) = a) ∧
        (∀ f : S, IsLocalRing.residue A (χ f) = χ₀ f) ∧ χ (φ Polynomial.X) = c) ∧
    (∀ χ : S →+* A, (∀ a : A, χ (φ (Polynomial.C a)) = a) → (∀ f : S, IsLocalRing.residue A (χ f) =
      χ₀ f) →
      RingHom.ker χ = Ideal.span {φ Polynomial.X - φ (Polynomial.C (χ (φ Polynomial.X)))}) := by
  let : Algebra A[X] S := φ.toAlgebra
  let : Algebra A S := (φ.comp (algebraMap A A[X])).toAlgebra
  have : IsScalarTower A A[X] S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth A[X] S := hφs
  have : Algebra.FormallyUnramified A[X] S := hφu
  have : Algebra.EssFiniteType A[X] S := hφf
  obtain ⟨P, M, hP, hM⟩ :=
    (Algebra.essFiniteType_iff_exists_subalgebra (R := A) (S := S)).mp
      (Algebra.EssFiniteType.comp A A[X] S)
  let : Algebra.FiniteType A P := hP
  let : IsLocalization M S := hM
  let : Algebra.FinitePresentation A P := Algebra.FinitePresentation.of_finiteType.mp hP
  exact HenselSectionsFP.existsUnique_section_and_ker_eq_span M χ₀ hχ₀ hχ₀C hχ₀t
end HenselianLocalRing
end ProofImplementation
