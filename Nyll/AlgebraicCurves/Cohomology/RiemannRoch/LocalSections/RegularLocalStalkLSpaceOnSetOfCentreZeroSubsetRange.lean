/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqFinset
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermMemLSpaceOnSetOfCentreZero

/-! # Recognition of a regular stalk by approximation

Two different centres above the same point would admit a common regular function
which is a unit at just one of them. Descent to the stalk rules this out.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry WithZero

namespace AlgebraicCurve

theorem isRegularLocalRing_stalk_of_lSpaceOn_setOf_centre_zero_subset_range
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] (z : C)
    (hSfin : let := (baseToFunctionField c).toAlgebra; (stalkCentres k z).Finite)
    (hδ : let := (baseToFunctionField c).toAlgebra;
      (lSpaceOn (stalkCentres k z) 0 : Set C.functionField) ⊆
        Set.range (algebraMap (C.presheaf.stalk z) C.functionField)) :
    IsRegularLocalRing (C.presheaf.stalk z) := by
  classical
  let := (baseToFunctionField c).toAlgebra
  let S := stalkCentres k z
  let ι := algebraMap (C.presheaf.stalk z) C.functionField
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have descend (x : C.functionField) (hx : ∀ w ∈ S, w.adicValuation x ≤ 1) :
      ∃ t, ι t = x := by
    apply hδ
    simpa only [SetLike.mem_coe, mem_lSpaceOn_iff, zero_apply, exp_zero] using hx
  obtain ⟨v, hv⟩ | empty := S.eq_empty_or_nonempty.symm
  · let ρ := ι.codRestrict v.toValuationSubring
      (fun t => v.mem_iff_adicValuation_le_one.mpr (hv t).1)
    obtain ⟨x, values⟩ := Place.exists_forall_adicValuation_sub_eq hSfin.toFinset
      (fun _ => 0) (fun w => if w = v then -1 else 0)
    simp only [sub_zero, Set.Finite.mem_toFinset] at values
    obtain ⟨t, ht⟩ := descend x fun w hw => by
      rw [values w hw, ← exp_zero, exp_le_exp]
      split <;> omega
    have nonunit : ¬IsUnit t := by
      intro ht'
      have e := (v.adicValuation_coe_eq_one_iff (ρ t)).mpr (ht'.map ρ)
      change v.adicValuation (ι t) = 1 at e
      rw [ht, values v hv, ite_eq_left rfl, ← exp_zero] at e
      exact (show (-1 : ℤ) ≠ 0 by decide) (exp_injective e)
    have unique (w : Place k C.functionField) (hw : w ∈ S) : w = v := by
      by_contra ne
      have lt : w.adicValuation (ι t) < 1 :=
        (hw t).2 ((IsLocalRing.mem_maximalIdeal t).mpr nonunit)
      rw [ht, values w hw, ite_eq_right ne, exp_zero] at lt
      exact lt_irrefl _ lt
    refine IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective ρ ?_).symm
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨s, hs⟩ := descend y fun w hw => by
      rw [unique w hw]
      exact v.adicValuation_le_one_of_mem y.property
    exact ⟨s, Subtype.ext hs⟩
  · have surj : Function.Surjective ι :=
      fun y => descend y fun w hw => (Set.notMem_empty w (empty ▸ hw)).elim
    exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofBijective ι ⟨inj, surj⟩).symm

end AlgebraicCurve
