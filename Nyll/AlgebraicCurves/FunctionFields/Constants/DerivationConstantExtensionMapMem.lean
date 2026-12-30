/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Mathlib.RingTheory.Etale.Field
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LinearIndependentConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.Orders.UniqueValuationSubLtOne
public import Nyll.AlgebraicCurves.FunctionFields.Constants.MemSpanRangeAlgebraMapConstantExtension
import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Nyll.AlgebraicCurves.Places.ValuationRings.ToSubringEqIsIntegrallyClosedIn
import Nyll.SchemeTheory.RingTheory.Derivation.TensorProduct
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Valuation.LocalSubring
import StacksFrontier.RingTheory.Derivation.Localization
import Mathlib.RingTheory.Flat.Basic

/-!
# Horizontal derivations on a constant extension

Extend the derivation of the constants on the tensor product and localize it to the field.
For each place, tensor its restriction ring with the new constants. The resulting normal
Noetherian ring localized at the centre is already the given place ring. This lets the
quotient rule handle both old and new places.
-/

public section

namespace AlgebraicCurve

open scoped TensorProduct nonZeroDivisors

namespace HorizontalDerivation

variable {K F E M : Type*} [Field K] [Field F] [Field E] [Field M]
    [Algebra K F] [Algebra K E] [Algebra E M] [Algebra F M] [Algebra K M]
    [IsScalarTower K E M] [IsScalarTower K F M]

private theorem fractions {R : Type*} [CommRing R] [IsDomain R] [Algebra R M]
    [FaithfulSMul R M] {S : Set M} (h : IntermediateField.adjoin E S = ⊤)
    (le : ∀ a ∈ Algebra.adjoin E S, a ∈ Set.range (algebraMap R M)) : IsFractionRing R M := by
  apply IsFractionRing.of_field
  intro z
  have hz : z ∈ IntermediateField.adjoin E S := by
    rw [h]
    exact IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  obtain ⟨u, rfl⟩ := le a ha
  obtain ⟨v, rfl⟩ := le b hb
  exact ⟨u, v, eq⟩

omit [Algebra K E] [IsScalarTower K E M] in
private theorem stable_localization [IsAlgClosed E] [IsCurveOver E M]
    (D : Derivation K M M) (P : Place E M) (B : Subring M)
    [IsNoetherianRing B] (normal : IsNormalRing B)
    (constants : ∀ e : E, algebraMap E M e ∈ B)
    (inside : B ≤ P.toValuationSubring.toSubring)
    (fraction : ∀ z : M, ∃ a b : B, z = (a : M) / b)
    (stable : ∀ z ∈ B, D z ∈ P.toValuationSubring) :
    ∀ z ∈ P.toValuationSubring, D z ∈ P.toValuationSubring := by
  have : IsLocalRing P.toValuationSubring.toSubring :=
    inferInstanceAs (IsLocalRing P.toValuationSubring)
  let i := Subring.inclusion inside
  let p := (IsLocalRing.maximalIdeal P.toValuationSubring.toSubring).comap i
  let S := (LocalSubring.ofPrime B p).toSubring
  have clear (x : S) : ∃ (a b : B) (c : M), c ∈ P.toValuationSubring ∧
      (b : M) * c = 1 ∧ (x : M) * b = (a : M) := by
    obtain ⟨⟨a, b⟩, eq⟩ := IsLocalization.surj p.primeCompl x
    have unit : IsUnit (i b) := IsLocalRing.notMem_maximalIdeal.mp b.property
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp unit
    exact ⟨a, b, c, c.property, congrArg Subtype.val hc, congrArg Subtype.val eq⟩
  have incl : S ≤ P.toValuationSubring.toSubring := by
    intro z hz
    obtain ⟨a, b, c, hc, inv, eq⟩ := clear ⟨z, hz⟩
    have value : z = (a : M) * c := by
      rw [← eq, mul_assoc, inv, mul_one]
    rw [value]
    exact mul_mem (inside a.property) hc
  have proper : S ≠ ⊤ := by
    intro he
    apply P.ne_top'
    apply top_unique
    intro z _
    apply incl
    rw [he]
    trivial
  have : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S p
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing p.primeCompl S inferInstance
  have : FaithfulSMul S M := (faithfulSMul_iff_algebraMap_injective S M).mpr Subtype.val_injective
  have : IsFractionRing S M := by
    refine IsFractionRing.of_field S M fun z => ?_
    obtain ⟨a, b, h⟩ := fraction z
    exact ⟨algebraMap B S a, algebraMap B S b, h⟩
  have closed : IsIntegrallyClosedIn S M :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn M).mp (normal.atPrime p S).2
  obtain ⟨Q, eq⟩ :=
    exists_place_toSubring_eq_of_isIntegrallyClosedIn_of_isNoetherianRing S closed
      (fun e => LocalSubring.le_ofPrime B p (constants e)) proper
  have same : Q = P := Place.eq_of_toValuationSubring_le (show Q.toValuationSubring.toSubring ≤
    P.toValuationSubring.toSubring by rw [eq]; exact incl)
  intro z hz
  have hzS : z ∈ S := by
    rw [← eq, same]
    exact hz
  obtain ⟨a, b, c, hc, inv, rel⟩ := clear ⟨z, hzS⟩
  have relation : z * (b : M) = a := rel
  have formula : D z = (D a - z * D b) * c := by
    rw [← relation, D.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left,
      mul_comm (b : M), mul_assoc, inv, mul_one]
  rw [formula]
  exact mul_mem (sub_mem (stable a a.property) (mul_mem hz (stable b b.property))) hc

private theorem stable_chart [PerfectField K] [IsAlgClosed E] [IsCurveOver E M]
    (D : Derivation K M M) (fixed : ∀ f : F, D (algebraMap F M f) = 0)
    (coeff : ∀ e : E, D (algebraMap E M e) ∈ Set.range (algebraMap E M))
    (P : Place E M) (gen : IntermediateField.adjoin E (Set.range (algebraMap F M)) = ⊤)
    (inj : Function.Injective (Algebra.TensorProduct.lift (Algebra.ofId E M)
      (IsScalarTower.toAlgHom K F M) (fun _ _ => Commute.all _ _)))
    (A : Type*) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra K A]
    [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F] [Algebra.EssFiniteType K A]
    (regular : ∀ a : A, algebraMap F M (algebraMap A F a) ∈ P.toValuationSubring) :
    ∀ z ∈ P.toValuationSubring, D z ∈ P.toValuationSubring := by
  let j := IsScalarTower.toAlgHom K A F
  let f := (IsScalarTower.toAlgHom K F M).comp j
  let m : E ⊗[K] A →ₐ[E] M :=
    Algebra.TensorProduct.lift (Algebra.ofId E M) f (fun _ _ => Commute.all _ _)
  have mono : Function.Injective m := by
    let g := Algebra.TensorProduct.map (AlgHom.id K E) j
    have hg : Function.Injective g :=
      TensorProduct.map_injective_of_flat_flat (LinearMap.id : E →ₗ[K] E) j.toLinearMap
        (fun _ _ h => h) (IsFractionRing.injective A F)
    have comp : ∀ x, m x = (Algebra.TensorProduct.lift (Algebra.ofId E M)
        (IsScalarTower.toAlgHom K F M) (fun _ _ => Commute.all _ _)) (g x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | tmul a b =>
        simp only [g, m, f, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply, AlgHom.comp_apply]
    exact fun a b h => hg (inj ((comp a).symm.trans (h.trans (comp b))))
  let B := m.range.toSubring
  have : IsNoetherianRing (E ⊗[K] A) := Algebra.EssFiniteType.isNoetherianRing E _
  have : IsNoetherianRing B :=
    isNoetherianRing_of_ringEquiv _ (AlgEquiv.ofInjective m mono).toRingEquiv
  have normal : IsNormalRing B :=
    IsNormalRing.congr (AlgEquiv.ofInjective m mono).toRingEquiv (normal_tensor K E A)
  have elem (a : A) : f a ∈ m.range := by
    refine ⟨(1 : E) ⊗ₜ[K] a, ?_⟩
    change algebraMap E M 1 * f a = _
    rw [map_one, one_mul]
  have full : IntermediateField.adjoin E (Set.range f) = ⊤ := by
    apply top_unique
    rw [← gen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    rw [map_div₀]
    exact div_mem (IntermediateField.subset_adjoin E _ ⟨a, rfl⟩)
      (IntermediateField.subset_adjoin E _ ⟨b, rfl⟩)
  have le : Algebra.adjoin E (Set.range f) ≤ m.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨a, rfl⟩
    exact elem a
  have : FaithfulSMul B M := (faithfulSMul_iff_algebraMap_injective B M).mpr Subtype.val_injective
  have : IsFractionRing B M :=
    fractions full fun a ha => ⟨⟨a, le ha⟩, rfl⟩
  have both : ∀ z ∈ B, z ∈ P.toValuationSubring ∧ D z ∈ P.toValuationSubring := by
    intro z hz
    change z ∈ m.range at hz
    obtain ⟨x, rfl⟩ := hz
    induction x using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add, map_add]
      exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | tmul e a =>
      change algebraMap E M e * algebraMap F M (algebraMap A F a) ∈ P.toValuationSubring ∧
        D (algebraMap E M e * algebraMap F M (algebraMap A F a)) ∈ P.toValuationSubring
      obtain ⟨d, hd⟩ := coeff e
      rw [D.leibniz, fixed, ← hd, smul_zero, zero_add, smul_eq_mul]
      exact ⟨mul_mem (P.algebraMap_mem' e) (regular a),
        mul_mem (regular a) (P.algebraMap_mem' d)⟩
  refine stable_localization D P B normal (fun e => m.range.algebraMap_mem e)
    (fun {_} h => (both _ h).1) ?_ (fun z h => (both z h).2)
  intro z
  obtain ⟨a, b, -, eq⟩ := IsFractionRing.div_surjective (A := B) z
  exact ⟨a, b, eq.symm⟩

end HorizontalDerivation

open HorizontalDerivation
theorem _root_.AlgebraicCurve.exists_derivation_constantFieldExtension_map_mem
    (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    [IsCurveOver K F] [IsCurveOver E FE]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (δ : Derivation K E E) :
    ∃ D : Derivation K FE FE,
      (∀ f : F, D (algebraMap F FE f) = 0) ∧
      (∀ e : E, D (algebraMap E FE e) = algebraMap E FE (δ e)) ∧
      ∀ (P : Place E FE) (z : FE), z ∈ P.toValuationSubring → D z ∈ P.toValuationSubring := by
  classical
  let T := E ⊗[K] F
  let μ : T →ₐ[E] FE := Algebra.TensorProduct.lift (Algebra.ofId E FE)
    (IsScalarTower.toAlgHom K F FE) (fun _ _ => Commute.all _ _)
  have inj : Function.Injective μ :=
    constantExtensionMulMap_injective hfg (hfgE.imp fun _ h => h.1) hgen
  have : IsDomain T := Function.Injective.isDomain μ.toRingHom inj
  let : Algebra T FE := μ.toRingHom.toAlgebra
  have : IsScalarTower K T FE :=
    IsScalarTower.of_algebraMap_eq fun k => ((μ.restrictScalars K).commutes k).symm
  have : FaithfulSMul T FE := (faithfulSMul_iff_algebraMap_injective T FE).mpr inj
  have right (f : F) : algebraMap T FE ((1 : E) ⊗ₜ[K] f) = algebraMap F FE f := by
    change algebraMap E FE 1 * algebraMap F FE f = _
    rw [map_one, one_mul]
  have left (e : E) : algebraMap T FE (e ⊗ₜ[K] (1 : F)) = algebraMap E FE e := by
    change algebraMap E FE e * algebraMap F FE 1 = _
    rw [map_one, mul_one]
  have bound : Algebra.adjoin E (Set.range (algebraMap F FE)) ≤ μ.range := by
    apply Algebra.adjoin_le
    rintro _ ⟨f, rfl⟩
    exact ⟨(1 : E) ⊗ₜ[K] f, right f⟩
  have : IsFractionRing T FE := fractions hgen fun _ h => bound h
  let D := (δ.tensorLeft F).localization T⁰ FE
  have fixed (f : F) : D (algebraMap F FE f) = 0 := by
    rw [← right]
    unfold D
    rw [Derivation.localization_algebraMap, Derivation.tensorLeft_tmul, Derivation.map_one_eq_zero,
      TensorProduct.zero_tmul, map_zero]
  have coeff (e : E) : D (algebraMap E FE e) = algebraMap E FE (δ e) := by
    rw [← left]
    unfold D
    rw [Derivation.localization_algebraMap, Derivation.tensorLeft_tmul, left]
  refine ⟨D, fixed, coeff, ?_⟩
  intro P
  have : PerfectField K := IsAlgClosed.perfectField K
  obtain ⟨x, -, fd⟩ := hfg
  have : Algebra.EssFiniteType K F := essFiniteType_of_finiteDimensional_adjoin_simple fd
  have stable := stable_chart D fixed (fun e => ⟨δ e, (coeff e).symm⟩) P hgen inj
  by_cases h : P.toValuationSubring.comap (algebraMap F FE) = ⊤
  · apply stable F
    intro a
    change a ∈ P.toValuationSubring.comap (algebraMap F FE)
    rw [h]
    trivial
  · have hc (a : K) : algebraMap F FE (algebraMap K F a) ∈ P.toValuationSubring := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K E FE]
      exact P.algebraMap_mem' _
    obtain ⟨v, hv⟩ := Place.exists_toValuationSubring_eq_comap_of_ne_top
      (algebraMap F FE) P hc h
    have : Algebra.EssFiniteType K v.toValuationSubring :=
      v.essFiniteType_of_isCurveOver
    apply stable v.toValuationSubring
    intro a
    change (a : F) ∈ P.toValuationSubring.comap (algebraMap F FE)
    rw [← hv]
    exact a.property

end AlgebraicCurve
