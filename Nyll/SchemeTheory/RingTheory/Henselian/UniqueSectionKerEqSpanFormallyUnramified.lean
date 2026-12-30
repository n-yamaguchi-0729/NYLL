/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Henselian.AlgHomLiftIsSmoothAt
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.TensorProduct.Quotient
import StacksFrontier.RingTheory.EssentialFiniteness.Composition
import StacksFrontier.RingTheory.Henselian.UnramifiedAlgHomExt

/-!
# Henselian sections after specializing a polynomial parameter

Specialization is base change along polynomial evaluation. Stacks 07DS gives a
finite presentation model for the specialization, and Stacks 0H74 lifts its
residue point. Stacks 04GK determines the section uniquely.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.LocalizedHenselianSection

open IsLocalRing Polynomial

universe u v w

namespace HenselSectionsFP

variable {A : Type u} [CommRing A]
variable {S : Type v} [CommRing S] [Algebra A[X] S]

private theorem polynomial_algebraMap_coeff [Algebra A S] [IsScalarTower A A[X] S]
    (a : A) : algebraMap A[X] S (C a) = algebraMap A S a := by
  rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply A A[X] S]

private theorem specialization_formal_properties [Algebra A S] [IsScalarTower A A[X] S] (c : A) :
    let B := S ⧸ Ideal.span {algebraMap A[X] S X - algebraMap A[X] S (C c)}
    (Algebra.FormallySmooth A[X] S → Algebra.FormallySmooth A B) ∧
      (Algebra.FormallyUnramified A[X] S → Algebra.FormallyUnramified A B) := by
  let I := Ideal.span ({X - C c} : Set A[X])
  let K := A[X] ⧸ I
  let : Algebra A[X] A := (evalRingHom c).toAlgebra
  let : IsScalarTower A A[X] A := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change a = (C a).eval c
    rw [eval_C]
  have hI : I.map (algebraMap A[X] S) =
      Ideal.span {algebraMap A[X] S X - algebraMap A[X] S (C c)} := by
    change (Ideal.span {X - C c}).map (algebraMap A[X] S) = _
    rw [Ideal.map_span, Set.image_singleton, map_sub]
  let Q := S ⧸ I.map (algebraMap A[X] S)
  let : IsScalarTower A K Q := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change Ideal.Quotient.mk _ (algebraMap A S a) =
      algebraMap K Q (Ideal.Quotient.mk I (algebraMap A A[X] a))
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient, ← IsScalarTower.algebraMap_apply A A[X] S]
  let eK : K ≃ₐ[A[X]] A :=
    AlgEquiv.ofCommutes (R := A[X]) (Polynomial.quotientSpanXSubCAlgEquiv c).toRingEquiv
      (fun _ ↦ rfl)
  let eTensor : TensorProduct A[X] K S ≃ₐ[A] TensorProduct A[X] A S :=
    (Algebra.TensorProduct.congr eK (AlgEquiv.refl : S ≃ₐ[A[X]] S)).restrictScalars A
  let eQ : Q ≃ₐ[A] TensorProduct A[X] K S :=
    AlgEquiv.restrictScalars (S := K) (A := Q) (B := TensorProduct A[X] K S) A
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor S I)
  let e : Q ≃ₐ[A] TensorProduct A[X] A S := eQ.trans eTensor
  let e' : (S ⧸ _) ≃ₐ[A] TensorProduct A[X] A S :=
    (Ideal.quotientEquivAlgOfEq A hI.symm).trans e
  exact ⟨fun _ ↦ Algebra.FormallySmooth.of_equiv e'.symm,
    fun _ ↦ Algebra.FormallyUnramified.of_equiv e'.symm⟩

private theorem ker_eq_span [IsLocalRing A] [IsLocalRing S]
    [Algebra A S] [IsScalarTower A A[X] S] [Algebra.EssFiniteType A S]
    [Algebra.FormallyUnramified A[X] S]
    (χ : S →+* A) (hC : ∀ a, χ (algebraMap A[X] S (C a)) = a) :
    RingHom.ker χ =
      Ideal.span {algebraMap A[X] S X - algebraMap A[X] S (C (χ (algebraMap A[X] S X)))} := by
  let c := χ (algebraMap A[X] S X)
  let J : Ideal S := Ideal.span {algebraMap A[X] S X - algebraMap A[X] S (C c)}
  have hJ : J ≤ RingHom.ker χ := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ?_))
    rw [map_sub, hC, sub_eq_zero]
  let B := S ⧸ J
  let ρ : B →ₐ[A] A :=
    { Ideal.Quotient.lift J χ (fun _ hs ↦ RingHom.mem_ker.mp (hJ hs)) with
      commutes' a := by
        change Ideal.Quotient.lift J χ _ (algebraMap A B a) = a
        rw [IsScalarTower.algebraMap_apply A S B, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.lift_mk, ← polynomial_algebraMap_coeff]
        exact hC a }
  let : Algebra.FormallyUnramified A B :=
    (specialization_formal_properties (S := S) c).2 inferInstance
  have : Nontrivial B := ρ.toRingHom.domain_nontrivial
  have : IsLocalRing B :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have hJac : RingHom.ker ρ.toRingHom ≤ Ideal.jacobson (⊥ : Ideal B) := by
    rw [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top ρ.toRingHom)
  have hEq : AlgHom.id A B = (Algebra.ofId A B).comp ρ :=
    Stacks.Henselian.FiniteEtaleEquivalence.algHom_ext_of_le_jacobson A hJac fun b ↦
      Ideal.Quotient.eq.mpr (by
        change b - algebraMap A B (ρ b) ∈ RingHom.ker ρ.toRingHom
        change ρ (b - algebraMap A B (ρ b)) = 0
        rw [map_sub, ρ.commutes, Algebra.algebraMap_self_apply, sub_self])
  refine le_antisymm (fun s hs ↦ ?_) hJ
  have hρ : ρ (Ideal.Quotient.mk J s) = 0 := by
    change Ideal.Quotient.lift J χ _ (Ideal.Quotient.mk J s) = 0
    rw [Ideal.Quotient.lift_mk]
    exact RingHom.mem_ker.mp hs
  have h := AlgHom.congr_fun hEq (Ideal.Quotient.mk J s)
  change (Ideal.Quotient.mk J s : B) = algebraMap A B (ρ (Ideal.Quotient.mk J s)) at h
  rw [hρ, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

private theorem lift_residue_of_essentiallyFinitePresentation {B : Type v} [CommRing B]
    [Algebra A B] [IsLocalRing B] [HenselianLocalRing A] [Algebra.FormallySmooth A B]
    (hfp : (algebraMap A B).EssentiallyOfFinitePresentation) (p : B →ₐ[A] ResidueField A)
    (hp : RingHom.ker p.toRingHom = maximalIdeal B) :
    ∃ g : B →ₐ[A] A, ∀ b, residue A (g b) = p b := by
  unfold RingHom.EssentiallyOfFinitePresentation at hfp
  rw [toAlgebra_algebraMap] at hfp
  obtain ⟨T, _, _, _, _, _, M, _⟩ := hfp
  let j : T →ₐ[A] B := IsScalarTower.toAlgHom A T B
  let f : T →ₐ[A] ResidueField A := p.comp j
  let q : Ideal T := RingHom.ker f.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime f.toRingHom
  have hq : q = (maximalIdeal B).comap (algebraMap T B) := by
    rw [← hp]
    exact (RingHom.comap_ker p.toRingHom (algebraMap T B)).symm
  let : IsLocalization.AtPrime B (maximalIdeal B) :=
    IsLocalization.of_le_isUnit fun _ hx ↦ notMem_maximalIdeal.mp (Ideal.mem_primeCompl_iff.mp hx)
  let : IsLocalization.AtPrime B q := by
    have hcompl : q.primeCompl = ((maximalIdeal B).comap (algebraMap T B)).primeCompl := by
      ext t
      simp only [Ideal.mem_primeCompl_iff, hq]
    change IsLocalization q.primeCompl B
    rw [hcompl]
    exact IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M B (maximalIdeal B)
  let e : Localization.AtPrime q ≃ₐ[A] B :=
    AlgEquiv.restrictScalars (S := T) (A := Localization.AtPrime q) (B := B) A
      (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) B)
  let : Algebra.IsSmoothAt A q := Algebra.FormallySmooth.of_equiv e.symm
  obtain ⟨g, hg⟩ := HenselianLocalRing.exists_algHom_lift_of_isSmoothAt T f
  have hunit (t : q.primeCompl) : IsUnit (g t) :=
    (residue_ne_zero_iff_isUnit _).mp (by
      change algebraMap A (ResidueField A) (g t) ≠ 0
      rw [hg]
      exact fun ht ↦ (Ideal.mem_primeCompl_iff.mp t.property) (RingHom.mem_ker.mpr ht))
  let gB : B →ₐ[A] A := IsLocalization.liftAlgHom (M := q.primeCompl) hunit
  have hgB : (residue A).comp gB.toRingHom = p.toRingHom := by
    apply IsLocalization.ringHom_ext q.primeCompl
    refine RingHom.ext fun t ↦ ?_
    change residue A (gB (algebraMap T B t)) = f t
    exact (congrArg (residue A) (IsLocalization.lift_eq hunit t)).trans (hg t)
  exact ⟨gB, RingHom.congr_fun hgB⟩

theorem exists_section [HenselianLocalRing A] [IsLocalRing S]
    [Algebra A S] [IsScalarTower A A[X] S] [Algebra.FormallySmooth A[X] S]
    {P : Type w} [CommRing P] [Algebra A P] [Algebra.FinitePresentation A P] (M : Submonoid P)
    [Algebra P S] [IsLocalization M S] [IsScalarTower A P S]
    (χ₀ : S →+* ResidueField A) (hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
    (hχ₀C : ∀ a : A, χ₀ (algebraMap A[X] S (C a)) = IsLocalRing.residue A a)
    (hχ₀t : χ₀ (algebraMap A[X] S X) = 0)
    (c : A) (hc : IsLocalRing.residue A c = 0) :
    ∃ χ : S →+* A, (∀ a : A, χ (algebraMap A[X] S (C a)) = a) ∧
      (∀ f : S, IsLocalRing.residue A (χ f) = χ₀ f) ∧ χ (algebraMap A[X] S X) = c := by
  let t := algebraMap A[X] S X - algebraMap A[X] S (C c)
  let J := Ideal.span ({t} : Set S)
  let B := S ⧸ J
  let f : S →ₐ[A] ResidueField A :=
    { χ₀ with
      commutes' a := by
        rw [← polynomial_algebraMap_coeff]
        exact hχ₀C a }
  have hJ : J ≤ RingHom.ker f.toRingHom := by
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr ?_))
    change χ₀ (algebraMap A[X] S X - algebraMap A[X] S (C c)) = 0
    rw [map_sub, hχ₀t, hχ₀C, hc, sub_self]
  let p : B →ₐ[A] ResidueField A :=
    Ideal.Quotient.liftₐ J f fun _ hs ↦ RingHom.mem_ker.mp (hJ hs)
  let : Nontrivial B := p.toRingHom.domain_nontrivial
  let : IsLocalRing B :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let : IsLocalHom (Ideal.Quotient.mk J) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  have hp : RingHom.ker p.toRingHom = maximalIdeal B := by
    apply Ideal.comap_injective_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
    have hComp : p.toRingHom.comp (Ideal.Quotient.mk J) = χ₀ := RingHom.ext fun _ ↦ rfl
    rw [RingHom.comap_ker, hComp, hχ₀, IsLocalRing.maximalIdeal_comap]
  let : Algebra.FormallySmooth A B :=
    (specialization_formal_properties (S := S) c).1 inferInstance
  let : Algebra.FinitePresentation S B :=
    Algebra.FinitePresentation.quotient ⟨{t}, congrArg Ideal.span (Finset.coe_singleton t)⟩
  have hfpS : (algebraMap A S).EssentiallyOfFinitePresentation := by
    unfold RingHom.EssentiallyOfFinitePresentation
    rw [toAlgebra_algebraMap]
    exact essFP_reuniverse (R := A) (T := S) P M
  have hfpB : (algebraMap S B).EssentiallyOfFinitePresentation := by
    unfold RingHom.EssentiallyOfFinitePresentation
    rw [toAlgebra_algebraMap]
    exact essFP_reuniverse (R := S) (T := B) B (IsUnit.submonoid B)
  have hfp : (algebraMap A B).EssentiallyOfFinitePresentation := by
    rw [IsScalarTower.algebraMap_eq A S B]
    exact essFinitePresentation_comp hfpS hfpB
  obtain ⟨g, hg⟩ := lift_residue_of_essentiallyFinitePresentation hfp p hp
  let χ := g.comp (Ideal.Quotient.mkₐ A J)
  refine ⟨χ.toRingHom, fun a ↦ ?_, fun s ↦ hg (Ideal.Quotient.mk J s), ?_⟩
  · change χ (algebraMap A[X] S (C a)) = a
    rw [polynomial_algebraMap_coeff, χ.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  · have ht : χ t = 0 := by
      change g (Ideal.Quotient.mk J t) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero]
    change χ (algebraMap A[X] S X) = c
    rw [show t = algebraMap A[X] S X - algebraMap A[X] S (C c) from rfl,
      map_sub, sub_eq_zero, polynomial_algebraMap_coeff, χ.commutes, Algebra.algebraMap_self,
      RingHom.id_apply] at ht
    exact ht

theorem existsUnique_section_and_ker_eq_span
    [HenselianLocalRing A] [IsLocalRing S]
    [Algebra A S] [IsScalarTower A A[X] S]
    [Algebra.FormallySmooth A[X] S] [Algebra.FormallyUnramified A[X] S]
    {P : Type w} [CommRing P] [Algebra A P] [Algebra.FinitePresentation A P] (M : Submonoid P)
    [Algebra P S] [IsLocalization M S] [IsScalarTower A P S]
    (χ₀ : S →+* ResidueField A) (hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
    (hχ₀C : ∀ a, χ₀ (algebraMap A[X] S (C a)) = residue A a)
    (hχ₀t : χ₀ (algebraMap A[X] S X) = 0) :
    (∀ c : A, residue A c = 0 →
      ∃! χ : S →+* A, (∀ a, χ (algebraMap A[X] S (C a)) = a) ∧
        (∀ f, residue A (χ f) = χ₀ f) ∧ χ (algebraMap A[X] S X) = c) ∧
    (∀ χ : S →+* A, (∀ a, χ (algebraMap A[X] S (C a)) = a) →
      (∀ f, residue A (χ f) = χ₀ f) →
      RingHom.ker χ =
        Ideal.span {algebraMap A[X] S X - algebraMap A[X] S (C (χ (algebraMap A[X] S X)))}) := by
  let : Algebra.EssFiniteType P S := Algebra.EssFiniteType.of_isLocalization S M
  let : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A P S
  let : Algebra.EssFiniteType A[X] S := Algebra.EssFiniteType.of_comp A A[X] S
  refine ⟨fun c hc ↦ ?_, fun χ hC _ ↦ ker_eq_span χ hC⟩
  obtain ⟨χ, hC, hres, ht⟩ := exists_section M χ₀ hχ₀ hχ₀C hχ₀t c hc
  refine ⟨χ, ⟨hC, hres, ht⟩, fun χ' hχ' ↦ ?_⟩
  let : Algebra A[X] A := (evalRingHom c).toAlgebra
  let toAlgHom (f : S →+* A) (hCf : ∀ a, f (algebraMap A[X] S (C a)) = a)
      (htf : f (algebraMap A[X] S X) = c) : S →ₐ[A[X]] A :=
    { f with
      commutes' a := by
        have heval : f.comp (algebraMap A[X] S) = evalRingHom c := by
          apply Polynomial.ringHom_ext
          · intro b
            change f (algebraMap A[X] S (C b)) = (C b).eval c
            rw [hCf, eval_C]
          · change f (algebraMap A[X] S X) = X.eval c
            rw [htf, eval_X]
        exact RingHom.congr_fun heval a }
  have hJac : maximalIdeal A ≤ Ideal.jacobson (⊥ : Ideal A) := by
    rw [Ideal.jacobson_bot, IsLocalRing.ringJacobson_eq_maximalIdeal]
  have hEq : toAlgHom χ' hχ'.1 hχ'.2.2 = toAlgHom χ hC ht :=
    Stacks.Henselian.FiniteEtaleEquivalence.algHom_ext_of_le_jacobson A[X] hJac fun s ↦
      (hχ'.2.1 s).trans (hres s).symm
  exact congrArg AlgHom.toRingHom hEq

end HenselSectionsFP
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.LocalizedHenselianSection

namespace HenselianLocalRing

open _root_.AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs.LocalizedHenselianSection
open _root_.IsLocalRing _root_.Polynomial
universe u


theorem existsUnique_section_and_ker_eq_span_of_formallyUnramified_of_isLocalization
    {A : Type u} [CommRing A] [HenselianLocalRing A]
    {S : Type u} [CommRing S] [IsLocalRing S]
    (φ : Polynomial A →+* S) (hφs : φ.FormallySmooth) (hφu : φ.FormallyUnramified)
    (P : Type u) [CommRing P] [Algebra A P] [Algebra.FinitePresentation A P] (M : Submonoid P)
    [Algebra P S] [IsLocalization M S]
    (hPS : ∀ a : A, algebraMap P S (algebraMap A P a) = φ (Polynomial.C a))
    (χ₀ : S →+* ResidueField A) (_hχ₀ : RingHom.ker χ₀ = maximalIdeal S)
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
  have : IsScalarTower A P S := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change φ (algebraMap A A[X] a) = algebraMap P S (algebraMap A P a)
    rw [← C_eq_algebraMap, hPS]
  have : Algebra.FormallySmooth A[X] S := hφs
  have : Algebra.FormallyUnramified A[X] S := hφu
  exact HenselSectionsFP.existsUnique_section_and_ker_eq_span M χ₀ _hχ₀ hχ₀C hχ₀t
end HenselianLocalRing
end ProofImplementation
