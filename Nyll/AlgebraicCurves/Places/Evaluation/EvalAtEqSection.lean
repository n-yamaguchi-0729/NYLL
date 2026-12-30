/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq

/-! # A place from a section with principal kernel

Realize the localization inside the given fraction field. The kernel generates
its maximal ideal and reduction of each section recovers the given character.
-/

public section

namespace AlgebraicCurve

open IsLocalRing

private theorem valuation_of_localization {F : Type} [Field F] {S : Type} [CommRing S] [IsDomain S]
    [Algebra S F] [IsFractionRing S F] (O : Subalgebra S F) [IsDiscreteValuationRing O] :
    ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O := by
  have mem {x : F} (h : IsLocalization.IsInteger O x) : x ∈ O := by
    obtain ⟨a, rfl⟩ := h
    exact a.property
  exact fun x => (ValuationRing.isInteger_or_isInteger O x).imp mem mem

theorem exists_place_evalAt_eq_of_section_of_ker_eq_span
    {L F : Type} [Field L] [Field F] [Algebra L F] (A : ValuationSubring L)
    (S : Subring F) [IsLocalRing ↥S]
    (hAS : ∀ a : ↥A, algebraMap L F (a : L) ∈ S)
    (hfrac : ∀ f : F, ∃ a b : ↥S, (b : F) ≠ 0 ∧ f * (b : F) = (a : F))
    (T : ↥S) (c : ↥A) (hTc : (T : F) ≠ algebraMap L F (c : L))
    (χ : ↥S →+* ↥A) (hχa : ∀ a : ↥A, χ ⟨algebraMap L F (a : L), hAS a⟩ = a) (hχT : χ T = c)
    (hker : RingHom.ker χ = Ideal.span {T - ⟨algebraMap L F (c : L), hAS c⟩})
    (hnoeth : ∀ O : Subring F, (∀ f : F, f ∈ O ↔ ∃ a b : ↥S, b ∉ RingHom.ker χ ∧ f * (b : F) = (a :
      F)) →
      IsNoetherianRing ↥O) :
    ∃ P : Place L F,
      (∀ f : F, f ∈ P.toValuationSubring ↔ ∃ a b : ↥S, b ∉ RingHom.ker χ ∧ f * (b : F) = (a : F)) ∧
      (∀ g : ↥S, P.evalAt (g : F) = ((χ g : ↥A) : L)) ∧
      (∀ g : F, g ∈ S → g ∈ P.toValuationSubring ∧ ∃ h : P.evalAt g ∈ A,
        (IsUnit (⟨P.evalAt g, h⟩ : ↥A) ↔ ∃ g' ∈ S, g * g' = 1)) ∧
      P.evalAt (T : F) = (c : L) ∧
      (∀ s : F, s ∈ S → P.evalAt s = 0 →
        ∃ s' : F, s' ∈ S ∧ s = ((T : F) - algebraMap L F (c : L)) * s') := by
  let : Algebra S F := S.subtype.toAlgebra
  have faithful : FaithfulSMul S F :=
    (faithfulSMul_iff_algebraMap_injective S F).mpr Subtype.val_injective
  have frac : IsFractionRing S F := IsFractionRing.of_field S F fun x => by
    obtain ⟨a, b, hb, eq⟩ := hfrac x
    exact ⟨a, b, (eq_div_iff hb).mpr eq⟩
  let p := RingHom.ker χ
  have prime : p.IsPrime := RingHom.ker_isPrime χ
  let O := Localization.subalgebra.ofField F p.primeCompl p.primeCompl_le_nonZeroDivisors
  have loc : IsLocalization.AtPrime O p := Localization.subalgebra.isLocalization_ofField
    F p.primeCompl p.primeCompl_le_nonZeroDivisors
  have localO : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O p
  have fractions (f : F) :
      f ∈ O ↔ ∃ a b : ↥S, b ∉ p ∧ f * (b : F) = (a : F) := by
    change (∃ a b : ↥S, ∃ _ : b ∉ p, f = (a : F) * (b : F)⁻¹) ↔ _
    have nz {b : ↥S} (hb : b ∉ p) : (b : F) ≠ 0 :=
      fun eq => hb ((show b = 0 from Subtype.ext eq).symm ▸ p.zero_mem)
    constructor
    · rintro ⟨a, b, hb, eq⟩
      exact ⟨a, b, hb, (eq_div_iff (nz hb)).mp (eq.trans (div_eq_mul_inv _ _).symm)⟩
    · rintro ⟨a, b, hb, eq⟩
      exact ⟨a, b, hb, ((eq_div_iff (nz hb)).mpr eq).trans (div_eq_mul_inv _ _)⟩
  have noeth : IsNoetherianRing O := hnoeth O.toSubring fractions
  let sectionMap : ↥A → ↥S := fun a => ⟨_, hAS a⟩
  let t := T - sectionMap c
  have generator : maximalIdeal O = Ideal.span {algebraMap S O t} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p O,
      show p = Ideal.span {t} from hker, Ideal.map_span, Set.image_singleton]
  have proper : ¬ IsField O := by
    rw [isField_iff_maximalIdeal_eq, generator, Ideal.span_singleton_eq_bot]
    exact fun e => hTc (sub_eq_zero.mp (congrArg (fun a : O => (a : F)) e))
  have dvr : IsDiscreteValuationRing O := by
    apply ((IsDiscreteValuationRing.TFAE O proper).out 5 1).mp
    exact ⟨⟨algebraMap S O t, by rw [generator, Ideal.submodule_span_eq]⟩⟩
  let V : ValuationSubring F :=
    { O.toSubring with mem_or_inv_mem' := valuation_of_localization O }
  have nontrivialV : V ≠ ⊤ := by
    intro top
    apply proper
    apply (IsFractionRing.surjective_iff_isField (R := O) (K := F)).mp
    intro x
    have hx : x ∈ V := top.symm ▸ ValuationSubring.mem_top x
    exact ⟨⟨x, hx⟩, rfl⟩
  have constants (x : L) : algebraMap L F x ∈ V := by
    obtain ⟨a, b, regular, eq⟩ := IsFractionRing.div_surjective A x
    have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp regular
    apply (fractions _).mpr
    refine ⟨sectionMap a, sectionMap b, ?_, ?_⟩
    · exact fun h => hb ((hχa b).symm.trans (RingHom.mem_ker.mp h))
    · change algebraMap L F x * algebraMap L F (b : L) = algebraMap L F (a : L)
      rw [← map_mul]
      exact congrArg (algebraMap L F) ((eq_div_iff
        (show (b : L) ≠ 0 from fun h => hb (Subtype.ext h))).mp eq.symm)
  let P : Place L F := ⟨V, constants, nontrivialV, (inferInstance : IsPrincipalIdealRing O)⟩
  have reduction (g : ↥S) : P.evalAt (g : F) = (χ g : L) := by
    apply P.evalAt_eq_of_sub_mem_nonunits
    let d := g - sectionMap (χ g)
    have hd : d ∈ p := RingHom.mem_ker.mpr
      ((map_sub χ g _).trans (sub_eq_zero.mpr (hχa (χ g)).symm))
    exact (V.coe_mem_nonunits_iff (a := algebraMap S O d)).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff O p d).mpr hd)
  refine ⟨P, fractions, reduction, ?_, (reduction T).trans (congrArg Subtype.val hχT), ?_⟩
  · intro g hg
    let a : ↥S := ⟨g, hg⟩
    have localχ : IsLocalHom χ := IsLocalHom.of_surjective χ fun x => ⟨sectionMap x, hχa x⟩
    refine ⟨O.algebraMap_mem a, ?_⟩
    rw [show P.evalAt g = (χ a : L) from reduction a]
    refine ⟨(χ a).property, ?_⟩
    change IsUnit (χ a) ↔ _
    rw [isUnit_map_iff χ a, isUnit_iff_exists_inv]
    constructor
    · rintro ⟨b, eq⟩
      exact ⟨b, b.property, congrArg Subtype.val eq⟩
    · rintro ⟨b, hb, eq⟩
      exact ⟨⟨b, hb⟩, Subtype.ext eq⟩
  · intro s hs zero
    have mem : (⟨s, hs⟩ : ↥S) ∈ RingHom.ker χ :=
      RingHom.mem_ker.mpr (Subtype.ext ((reduction ⟨s, hs⟩).symm.trans zero))
    rw [hker, Ideal.mem_span_singleton] at mem
    obtain ⟨b, eq⟩ := mem
    exact ⟨b, b.property, congrArg Subtype.val eq⟩

end AlgebraicCurve
