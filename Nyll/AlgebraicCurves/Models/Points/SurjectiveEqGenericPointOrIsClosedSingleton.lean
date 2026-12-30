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
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.KrullDimension.Zero
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes

/-!
# Curve Model surjective and eq generic Point or is Closed singleton of is Iso stalk Map
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModelPointClassification

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace PointsL8

theorem eq_genericPoint_of_isField {C : Scheme.{u}} [IsIntegral C] (x : C)
    (hfield : IsField (C.presheaf.stalk x)) : x = genericPoint C := by
  have hη : genericPoint C ∈ Set.range (C.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes x
  obtain ⟨p, hp⟩ := hη
  have hsub : Subsingleton (PrimeSpectrum (C.presheaf.stalk x)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr hfield
  have hp' : p = IsLocalRing.closedPoint (C.presheaf.stalk x) :=
    @Subsingleton.elim (PrimeSpectrum (C.presheaf.stalk x)) hsub _ _
  rw [hp', Scheme.fromSpecStalk_closedPoint] at hp
  exact hp

end PointsL8

end AlgebraicCurves.Models.Proofs.CurveModelPointClassification

section PublicStatement

universe u v
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicCurve
open _root_.AlgebraicCurves.Models.Proofs.CurveModelPointClassification

namespace AlgebraicCurve.CurveModel

theorem surjective_and_eq_genericPoint_or_isClosed_singleton_of_isIso_stalkMap
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k)) [IsIntegral C]
      [IsProper c]
    {F : Type v} [Field F] [Algebra k F] (M : AlgebraicCurve.CurveModel k F)
    (ν : M.C ⟶ C) (hν : ν ≫ c = M.toBase)
    (hbir : IsIso (ν.stalkMap (genericPoint M.C))) :
    Function.Surjective ν.base ∧ ∀ z : C, z = genericPoint C ∨ IsClosed ({z} : Set C) := by
  have : IsProper (ν ≫ c) := by
    rw [hν]
    infer_instance
  have : IsProper ν := IsProper.of_comp ν c
  have dominantIff := tfae_isDominant_of_isIntegral ν
  have hinjective : ∃ x : M.C, Function.Injective (ν.stalkMap x) :=
    ⟨genericPoint M.C, (ConcreteCategory.bijective_of_isIso
      (ν.stalkMap (genericPoint M.C))).1⟩
  have : IsDominant ν := (dominantIff.out 1 5).mpr hinjective
  have hη := (dominantIff.out 1 2).mp (inferInstance : IsDominant ν)
  have hsurj : Surjective ν :=
    surjective_of_isDominant_of_isClosed_range ν ν.isClosedMap.isClosed_range
  refine ⟨hsurj.surj, fun z => or_iff_not_imp_left.mpr fun hz => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj.surj z
  have hx : x ≠ genericPoint M.C := fun e => hz ((congrArg ν.base e).trans hη)
  have hclosed := AlgebraicCurve.isClosed_singleton_of_ne_genericPoint M.toBase x hx
  simpa only [Set.image_singleton] using ν.isClosedMap {x} hclosed

end AlgebraicCurve.CurveModel

end PublicStatement
end ProofImplementation
