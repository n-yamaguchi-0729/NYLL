/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Models.FunctionFields.ApplyGenericPointEqAlgEquivFunctionField
public import Nyll.AlgebraicCurves.Models.Points.SurjectiveEqGenericPointOrIsClosedSingleton
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Sheaves.Stalks
import Nyll.AlgebraicCurves.Models.Charts.FiniteComplIsOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ProperFiniteFibre

/-! # Finiteness over a curve from a generic stalk isomorphism -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve.CurveModel
open AlgebraicCurves.Models.Proofs.CurveModelPointClassification

universe u v

theorem AlgebraicCurve.CurveModel.isFinite_of_isIso_stalkMap
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
      [IsIntegral C] [IsProper c]
    {F : Type v} [Field F] [Algebra k F] (M : AlgebraicCurve.CurveModel k F)
    (ν : M.C ⟶ C) (hν : ν ≫ c = M.toBase)
    (hbir : IsIso (ν.stalkMap (genericPoint M.C))) :
    IsFinite ν := by
  have : IsProper (ν ≫ c) := by rw [hν]; infer_instance
  have proper := IsProper.of_comp ν c
  refine (isFinite_iff_isProper_and_forall_finite_preimage_singleton ν).mpr ⟨proper, ?_⟩
  have generic := (apply_genericPoint_eq_and_nonempty_algEquiv_functionField_of_isIso_stalkMap
    k c M ν hν hbir).1
  intro z
  by_cases hz : z = genericPoint C
  · apply (Set.finite_singleton (genericPoint M.C)).subset
    intro x hx
    have equal : ν.base x = ν.base (genericPoint M.C) :=
      (show ν.base x = z from hx).trans (hz.trans generic.symm)
    change x = genericPoint M.C
    apply PointsL8.eq_genericPoint_of_isField
    apply (IsFractionRing.surjective_iff_isField (R := M.C.presheaf.stalk x)
      (K := M.C.functionField)).mp
    have surj : Function.Surjective (ν.stalkMap x ≫
        M.C.presheaf.stalkSpecializes (genericPoint_specializes x)) := by
      rw [← ν.stalkSpecializes_stalkMap (genericPoint M.C) x (genericPoint_specializes x)]
      exact (ConcreteCategory.bijective_of_isIso (ν.stalkMap (genericPoint M.C))).surjective.comp
        (ConcreteCategory.bijective_of_isIso
          (C.presheaf.stalkCongr (Inseparable.of_eq equal)).hom).surjective
    intro t
    obtain ⟨a, ha⟩ := surj t
    exact ⟨ν.stalkMap x a, ha⟩
  · have closed :=
      (surjective_and_eq_genericPoint_or_isClosed_singleton_of_isIso_stalkMap k c M ν hν hbir).2 z
    let U : M.C.Opens :=
      ⟨(ν ⁻¹' {z})ᶜ, ((closed.resolve_left hz).preimage ν.base.hom.continuous).isOpen_compl⟩
    have mem : genericPoint M.C ∈ U := fun e => hz
      ((show ν.base (genericPoint M.C) = z from e).symm.trans generic)
    have fin := AlgebraicCurve.finite_compl_of_isOpen M.toBase U ⟨_, mem⟩
    exact fin.subset fun _ h => fun hn => hn h
