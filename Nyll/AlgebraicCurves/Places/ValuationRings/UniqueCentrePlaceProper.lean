/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.ValuationCenter
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# A place has a unique centre on a proper integral scheme

Stacks supplies a local map to the valuation ring. Two such maps induce
morphisms that agree on the generic point, so separatedness identifies their
values at the closed point.
-/

public section

namespace AlgebraicCurves.Places.Proofs.ExistsUnique_centre_place_of_isProper

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace CentreL2

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem adicValuation_lt_one_of_not_isUnit (v : Place K F) {x : v.toValuationSubring}
    (hx : ¬ IsUnit x) : v.adicValuation (x : F) < 1 := by
  have bound := v.mem_iff_adicValuation_le_one.mp x.property
  exact bound.lt_of_ne (mt (v.adicValuation_coe_eq_one_iff x).mp hx)

end CentreL2

private theorem sameCenter {C : Scheme.{u}} [IsIntegral C] [C.IsSeparated]
    (V : ValuationSubring C.functionField) (x y : C)
    (f : C.presheaf.stalk x →+* V) (g : C.presheaf.stalk y →+* V)
    [IsLocalHom f] [IsLocalHom g]
    (hf : ∀ a, (f a : C.functionField) = algebraMap (C.presheaf.stalk x) C.functionField a)
    (hg : ∀ a, (g a : C.functionField) = algebraMap (C.presheaf.stalk y) C.functionField a) :
    x = y := by
  let incl : V →+* C.functionField := algebraMap V C.functionField
  let η := Spec.map (CommRingCat.ofHom incl)
  have : IsDominant η := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap incl)
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical incl).mpr
    rw [(RingHom.injective_iff_ker_eq_bot incl).mp Subtype.val_injective]
    exact bot_le
  have realize (z : C) (i : C.presheaf.stalk z →+* V) [IsLocalHom i]
      (hi : ∀ a, (i a : C.functionField) = algebraMap (C.presheaf.stalk z) C.functionField a) :
      ∃ l : Spec (.of V) ⟶ C, η ≫ l = C.fromSpecStalk (genericPoint C) ∧
        l (IsLocalRing.closedPoint V) = z := by
    refine ⟨Spec.map (CommRingCat.ofHom i) ≫ C.fromSpecStalk z, ?_, ?_⟩
    · have factor : CommRingCat.ofHom i ≫ CommRingCat.ofHom incl =
          C.presheaf.stalkSpecializes (genericPoint_specializes z) := by
        ext a
        exact hi a
      unfold η
      rw [← Spec.map_comp_assoc, factor, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    · exact (congrArg (fun p => C.fromSpecStalk z p)
        (IsLocalRing.comap_closedPoint i)).trans (C.fromSpecStalk_closedPoint (x := z))
  obtain ⟨a, ha, ax⟩ := realize x f hf
  obtain ⟨b, hb, by'⟩ := realize y g hg
  have eq : a = b := ext_of_isDominant η (ha.trans hb.symm)
  exact ax.symm.trans ((congrArg (fun l : Spec (.of V) ⟶ C =>
    l (IsLocalRing.closedPoint V)) eq).trans by')

theorem _root_.AlgebraicCurve.existsUnique_centre_place_of_isProper
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∀ v : Place k C.functionField, ∃! z : C, (∀ s : C.presheaf.stalk z,
          v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) ≤ 1 ∧
          (s ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z) →
            v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) < 1)) := by
  intro algebraC v
  obtain ⟨x, f, localMap, comp⟩ :=
    Stacks.BombieriStepanov.exists_isLocalHom_stalk_valuationSubring c
      v.toValuationSubring v.algebraMap_mem'
  refine ⟨x, ?_, ?_⟩
  · intro a
    rw [← comp a]
    refine ⟨v.mem_iff_adicValuation_le_one.mp (f a).property, fun ha => ?_⟩
    exact CentreL2.adicValuation_lt_one_of_not_isUnit v fun unit =>
      (IsLocalRing.mem_maximalIdeal a).mp ha (IsLocalHom.map_nonunit a unit)
  · intro y hy
    have : C.IsSeparated := ⟨by rw [← CategoryTheory.Limits.terminal.comp_from c]; infer_instance⟩
    let g : C.presheaf.stalk y →+* v.toValuationSubring :=
      (algebraMap (C.presheaf.stalk y) C.functionField).codRestrict v.toValuationSubring
        fun a => v.mem_iff_adicValuation_le_one.mpr (hy a).1
    have : IsLocalHom g := by
      constructor
      intro a unit
      by_contra bad
      exact ((hy a).2 ((IsLocalRing.mem_maximalIdeal a).mpr bad)).ne
        ((v.adicValuation_coe_eq_one_iff (g a)).mpr unit)
    exact sameCenter v.toValuationSubring y x g f (fun _ => rfl) comp

end AlgebraicCurves.Places.Proofs.ExistsUnique_centre_place_of_isProper
