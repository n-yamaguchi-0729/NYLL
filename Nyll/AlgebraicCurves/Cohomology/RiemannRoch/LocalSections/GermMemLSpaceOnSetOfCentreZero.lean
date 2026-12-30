/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Function-field germs are regular at the centres of their open set -/

public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AlgebraicCurve

/-- The valuations dominating the local ring at a point. -/
abbrev stalkCentres (k : Type u) [Field k] {C : Scheme.{u}} [IsIntegral C]
    [Algebra k C.functionField] (z : C) : Set (Place k C.functionField) :=
  {v | ∀ s : C.presheaf.stalk z,
    v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) ≤ 1 ∧
    (s ∈ IsLocalRing.maximalIdeal (C.presheaf.stalk z) →
      v.adicValuation (algebraMap (C.presheaf.stalk z) C.functionField s) < 1)}

/-- The valuations with a centre in an open set. -/
abbrev centresOn (k : Type u) [Field k] {C : Scheme.{u}} [IsIntegral C]
    [Algebra k C.functionField] (U : C.Opens) : Set (Place k C.functionField) :=
  {v | ∃ z : C, z ∈ U ∧ v ∈ stalkCentres k z}

theorem germ_mem_lSpaceOn_setOf_exists_centre_zero
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] (U : C.Opens) (hU : genericPoint C ∈ U) (t : Γ(C, U)) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    C.presheaf.germ U (genericPoint C) hU t ∈
      lSpaceOn (centresOn k U) 0 := by
  intro
  have : Nonempty U := ⟨⟨genericPoint C, hU⟩⟩
  change C.germToFunctionField U t ∈ _
  refine (mem_lSpaceOn_iff).2 ?_
  rintro v ⟨z, hzU, hz⟩
  simpa only [C.algebraMap_germ_eq_germToFunctionField hzU, zero_apply, WithZero.exp_zero]
    using (hz (C.presheaf.germ U z hzU t)).1

end AlgebraicCurve
