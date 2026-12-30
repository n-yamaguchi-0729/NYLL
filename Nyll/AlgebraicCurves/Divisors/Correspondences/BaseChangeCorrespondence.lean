/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Correspondences.MapDomainPlaceReductionCorrespondence
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantExtension
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.Orders.UniqueValuationSubLtOne
public import Nyll.AlgebraicCurves.Geometry.FundamentalIdentityAlong
public import Nyll.AlgebraicCurves.Divisors.Norm.NormFormulaAlongSeparableAlong
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.SeparableAlongCharZero
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Divisors.Semilinear.UniqueBaseAutEqSmulAlgebraMapEq

/-! # Extending a correspondence and its geometric support -/

@[expose] public section

namespace AlgebraicCurve

universe u v w x

open Divisor

namespace ConstantSpan

variable {K F E FE F' F'E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE]
    [Field F'] [Algebra K F'] [Field F'E] [Algebra E F'E] [Algebra F' F'E]
    [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra K F'E] [IsScalarTower K E F'E] [IsScalarTower K F' F'E]

theorem Presented.exists_transcendental (d : Presented K F) : ∃ t : F, Transcendental K t := by
  obtain ⟨t, h, _⟩ := d
  exact ⟨t, h⟩

private theorem lift [IsAlgClosed K]
    (f : Presented K F) (u : Presented E FE)
    (gu : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (g : Presented K F') (v : Presented E F'E)
    (gv : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (i : F →ₐ[K] F') :
    ∃ j : FE →ₐ[E] F'E, j.toRingHom.IsIntegral ∧ FiniteAlong E j ∧
      ∀ t, j (algebraMap F FE t) = algebraMap F' F'E (i t) := by
  obtain ⟨j, comm⟩ :=
    SemilinearAut.extendConstantEmbedding f u.exists_transcendental gu g v.exists_transcendental gv
      i
  have finite := u.finite v j
  refine ⟨j, ?_, finite, comm⟩
  let : Algebra FE F'E := algebraAlong j
  have : Module.Finite FE F'E := finite
  exact fun y => IsIntegral.of_finite FE y

variable [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    [IsCurveOver K F] [IsCurveOver K F'] [IsCurveOver E FE] [IsCurveOver E F'E]

/-- The second projection carries the fibre over a centre to centres.
The support of the transpose gives the converse for non-centred places. -/
private theorem project
    (f : Presented K F) (u : Presented E FE)
    (gu : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (g : Presented K F') (v : Presented E F'E)
    (gv : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (i j : F →ₐ[K] F') (hi : i.toRingHom.IsIntegral)
    (a b : FE →ₐ[E] F'E) (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
    (left : ∀ t, a (algebraMap F FE t) = algebraMap F' F'E (i t))
    (right : ∀ t, b (algebraMap F FE t) = algebraMap F' F'E (j t))
    {P Q : Place E FE} {e : F →ₐ[K] E} (h : Centre P e)
    (support : Q ∈ (Divisor.correspondence a b ha hb (Finsupp.single P 1)).support) :
    ∃ e' : F →ₐ[K] E, Centre Q e' := by
  classical
  obtain ⟨S, l, _, _, point, image, _⟩ := geometric f u gu g v gv i hi a ha left h
  obtain ⟨W, hp, hq⟩ :=
    (mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single
    a b ha hb (u.finite v a) (u.finite v b) P Q).1.mp support
  have member : W ∈ S.image l := by
    rw [image]
    exact Place.mem_fiberAlong.mpr hp
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp member
  exact ⟨σ.comp j, hq ▸ (point σ).restrict j b hb right⟩

end ConstantSpan

open ConstantSpan
open AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldExtension.W4B

theorem exists_baseChange_correspondence_of_constantFieldExtension
    (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (F' : Type w) [Field F'] [Algebra K F'] [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (_hFI : FundamentalIdentityAlong K φ hφ)
    (hfin : FiniteAlong K ψ) (_hN : NormFormulaAlong K ψ hfin)
    (E : Type x) (FE : Type*) [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE]
    [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE] [IsAlgClosed E] [IsCurveOver E FE]
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤) :
    ∃ (F'E : Type (max w x)) (_ : Field F'E) (_ : Algebra E F'E) (_ : Algebra F' F'E)
      (_ : Algebra K F'E) (_ : IsScalarTower K E F'E) (_ : IsScalarTower K F' F'E)
      (_ : IsCurveOver E F'E)
      (φE ψE : FE →ₐ[E] F'E) (hφE : φE.toRingHom.IsIntegral) (hψE : ψE.toRingHom.IsIntegral)
      (_ : FundamentalIdentityAlong E φE hφE) (hfinE : FiniteAlong E ψE)
      (_ : NormFormulaAlong E ψE hfinE),
      (∃ x' : F'E, Transcendental E x' ∧
        FiniteDimensional (IntermediateField.adjoin E ({x'} : Set F'E)) F'E) ∧
      IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤ ∧
      (∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f)) ∧
      (∀ f : F, ψE (algebraMap F FE f) = algebraMap F' F'E (ψ f)) ∧
      (∀ (P : Place E FE) (e : F →ₐ[K] E),
        (∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e f)) < 1) →
        ∀ (Q : Place E FE) (e' : F →ₐ[K] E),
        (∀ f : F, Q.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e' f)) < 1) →
          Divisor.correspondence φE ψE hφE hψE (Finsupp.single P 1) Q =
            (∑ᶠ σ ∈ {σ : F' →ₐ[K] E | σ.comp φ = e},
              Finsupp.single (σ.comp ψ) (1 : ℤ) : (F →ₐ[K] E) →₀ ℤ) e') ∧
      (∀ (P : Place E FE) (e : F →ₐ[K] E),
        (∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e f)) < 1) →
        ∀ Q : Place E FE, Divisor.correspondence φE ψE hφE hψE (Finsupp.single P 1) Q ≠ 0 →
          ∃ e' : F →ₐ[K] E, ∀ f : F,
            Q.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e' f)) < 1) ∧
      (∀ P : Place E FE, (∃ f : F, algebraMap F FE f ∉ P.toValuationSubring) →
        ∀ Q : Place E FE, Divisor.correspondence φE ψE hφE hψE (Finsupp.single P 1) Q ≠ 0 →
          ∃ f : F, algebraMap F FE f ∉ Q.toValuationSubring) := by
  classical
  have f : Presented K F := hfg
  have g : Presented K F' := f.extend hfin
  have u₀ : Presented E FE := hfgE
  obtain ⟨t, tr, dim⟩ := id hfg
  obtain ⟨tr', dim'⟩ := fg_of_finiteAlong ψ hfin tr dim
  obtain ⟨L, _, _, _, _, _, _, trL, dimL, genL⟩ :=
    exists_constantFieldExtension_core K F' E tr' dim'
  have v₀ : Presented E L := ⟨_, trL, dimL⟩
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap E FE).injective
  have : IsCurveOver K F' := g.curve
  have : IsCurveOver E L := v₀.curve
  obtain ⟨a, ha, fa, left⟩ := ConstantSpan.lift f u₀ hgen g v₀ genL φ
  obtain ⟨b, hb, fb, right⟩ := ConstantSpan.lift f u₀ hgen g v₀ genL ψ
  have support :=
    mem_support_correspondence_single_iff_exists_and_iff_mem_support_correspondence_single
    a b ha hb fa fb
  refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    v₀.curve, a, b, ha, hb, fundamentalIdentityAlong a ha fa (separableAlong_of_charZero a ha),
    fb, normFormulaAlong_of_separableAlong b fb (separableAlong_of_charZero b hb),
    v₀, genL, left, right, ?_, ?_, ?_⟩
  · intro P e hp Q d hq
    have c : Centre P e := hp
    have c' : Centre Q d := hq
    obtain ⟨S, l, mem, inj, point, image, simple⟩ :=
      geometric f u₀ hgen g v₀ genL φ hφ a ha left c
    have same : {σ : F' →ₐ[K] E | σ.comp φ = e} = (S : Set (F' →ₐ[K] E)) :=
      Set.ext fun σ => (mem σ).symm
    rw [same, finsum_mem_eq_finite_toFinset_sum _ S.finite_toSet,
      expansion, ← image, Finset.sum_image inj.injOn]
    have toFin : S.finite_toSet.toFinset = S :=
      Finset.ext fun σ => S.finite_toSet.mem_toFinset
    simp only [toFin, sum_apply]
    apply Finset.sum_congr rfl
    intro σ hs
    have member : l σ ∈ Place.fiberAlong a ha P := by
      rw [← image]
      exact Finset.mem_image_of_mem l hs
    have pr := (point σ).restrict ψ b hb right
    have eq : Q = (l σ).restrictAlong b hb ↔ d = σ.comp ψ := by
      constructor
      · intro h
        rw [← h] at pr
        exact c'.unique pr
      · intro h
        rw [← h] at pr
        exact Place.eq_of_forall_valuation_sub_lt_one_of_constantFieldExtension
          K F f E FE u₀ hgen d Q _ c' pr
    simp only [Finsupp.single_apply, eq, simple _ member, Nat.cast_one, mul_one]
  · intro P e hp Q hq
    exact ConstantSpan.project f u₀ hgen g v₀ genL φ ψ hφ a b ha hb left right
      (show Centre P e from hp) (Finsupp.mem_support_iff.mpr hq)
  · rintro P ⟨t, pole⟩ Q hq
    by_contra! regular
    obtain ⟨d, hd⟩ := (Place.existsUnique_valuation_sub_lt_one_of_constantFieldExtension
      K F f E FE u₀ hgen).2 Q regular
    obtain ⟨e, he⟩ := ConstantSpan.project f u₀ hgen g v₀ genL ψ φ hψ b a hb ha right left
      (show Centre Q d from hd) ((support P Q).2.mp (Finsupp.mem_support_iff.mpr hq))
    exact pole (he.value t).mem

end AlgebraicCurve
