/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Locus
public import StacksFrontier.RingTheory.FormallySmooth.Field
public import StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular
import StacksFrontier.RingTheory.CompleteIntersection.LocalRing
import StacksFrontier.RingTheory.DedekindDomain.TFAE

/-!
# Smoothness from regularity over a field
-/

public section

open IsLocalRing

/-- An essentially finite type local domain with a nonzero principal maximal ideal and
transcendentally separable residue field is formally smooth over its base field. -/
theorem Algebra.FormallySmooth.of_maximalIdeal_eq_span_of_isTranscendentalSeparable_residueField
    (k : Type*) [Field k] (A : Type*) [CommRing A] [IsLocalRing A] [IsDomain A]
    [IsNoetherianRing A] [Algebra k A] [Algebra.EssFiniteType k A]
    (u : A) (hu0 : u ≠ 0) (hu : maximalIdeal A = Ideal.span {u})
    [Algebra.IsTranscendentalSeparable k (ResidueField A)] : Algebra.FormallySmooth k A := by
  have hnfield : ¬ IsField A := fun h =>
    hu0 (Ideal.span_singleton_eq_bot.mp (hu.symm.trans (isField_iff_maximalIdeal_eq.mp h)))
  have hprincipal : (maximalIdeal A).IsPrincipal := ⟨u, hu⟩
  have : IsDiscreteValuationRing A :=
    ((IsDiscreteValuationRing.TFAE A hnfield).out 5 1).mp hprincipal
  obtain ⟨n, J, _, _, q, _, _⟩ :=
    CompleteIntersection.exists_finiteType_isLocalization_atPrime k A
  let e : A ≃ₐ[k] Localization.AtPrime q :=
    (IsLocalization.algEquiv q.primeCompl A (Localization.AtPrime q)).restrictScalars k
  let eκ : ResidueField A ≃ₐ[k] q.ResidueField := ResidueField.mapAlgEquiv e
  have hsmoothκ : Algebra.FormallySmooth k (ResidueField A) :=
    (Algebra.FormallySmooth.iff_isTranscendentalSeparable k (ResidueField A)).mpr inferInstance
  have : Algebra.IsTranscendentalSeparable k q.ResidueField :=
    (Algebra.FormallySmooth.iff_isTranscendentalSeparable k q.ResidueField).mp
      (Algebra.FormallySmooth.of_equiv (e := eκ))
  have hq : Algebra.FormallySmooth k (Localization.AtPrime q) :=
    (Algebra.isSmoothAt_iff_isRegularLocalRing (k := k) q A).mpr inferInstance
  exact (Algebra.FormallySmooth.iff_of_equiv e).mpr hq

theorem Algebra.FormallySmooth.of_maximalIdeal_eq_span_of_isSeparable_residueField
    (K₀ : Type*) [Field K₀] (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪] [IsDomain 𝒪]
    [IsNoetherianRing 𝒪] [Algebra K₀ 𝒪] [Algebra.EssFiniteType K₀ 𝒪]
    (u : 𝒪) (hu0 : u ≠ 0) (hu : maximalIdeal 𝒪 = Ideal.span {u})
    [Algebra.IsAlgebraic K₀ (ResidueField 𝒪)] [Algebra.IsSeparable K₀ (ResidueField 𝒪)] :
    Algebra.FormallySmooth K₀ 𝒪 :=
  Algebra.FormallySmooth.of_maximalIdeal_eq_span_of_isTranscendentalSeparable_residueField
    K₀ 𝒪 u hu0 hu

/-- Over a perfect field, the residue extension is automatically transcendentally separable. -/
theorem Algebra.FormallySmooth.of_maximalIdeal_eq_span_of_perfectField
    (K : Type*) [Field K] [PerfectField K] (𝒪 : Type*) [CommRing 𝒪] [IsLocalRing 𝒪] [IsDomain 𝒪]
    [IsNoetherianRing 𝒪] [Algebra K 𝒪] [Algebra.EssFiniteType K 𝒪]
    (u : 𝒪) (hu0 : u ≠ 0) (hu : maximalIdeal 𝒪 = Ideal.span {u}) :
    Algebra.FormallySmooth K 𝒪 :=
  Algebra.FormallySmooth.of_maximalIdeal_eq_span_of_isTranscendentalSeparable_residueField
    K 𝒪 u hu0 hu

/-- A finite type normal domain of dimension at most one over a perfect field is smooth. -/
theorem Algebra.Smooth.of_isIntegrallyClosed_of_krullDimLE_one_of_perfectField
    (k : Type*) [Field k] [PerfectField k] (B : Type*) [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] [IsIntegrallyClosed B] [Ring.KrullDimLE 1 B] :
    Algebra.Smooth k B := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : Algebra.FinitePresentation k B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hdim : ringKrullDim B ≤ 1 := by
    exact_mod_cast (Ring.krullDimLE_iff (R := B) (n := 1)).mp inferInstance
  have : IsDedekindDomain B :=
    Stacks.isDedekindDomain_iff_isIntegrallyClosed_ringKrullDim_le_one.mpr
      ⟨inferInstance, inferInstance, hdim⟩
  refine ⟨(Algebra.smoothLocus_eq_univ_iff (R := k) (A := B)).mp ?_, inferInstance⟩
  apply Set.eq_univ_of_forall
  intro p
  change Algebra.IsSmoothAt k p.asIdeal
  exact (Algebra.isSmoothAt_iff_isRegularLocalRing (k := k) p.asIdeal
    (Localization.AtPrime p.asIdeal)).mpr (IsRegularRing.isRegularLocalRing_localization p.asIdeal)
