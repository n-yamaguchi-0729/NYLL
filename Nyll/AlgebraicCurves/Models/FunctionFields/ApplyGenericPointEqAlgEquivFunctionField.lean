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
import Nyll.AlgebraicCurves.Models.Points.SurjectiveEqGenericPointOrIsClosedSingleton
import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes

/-!
# Curve Model apply generic Point eq and nonempty alg Equiv function Field of is Iso stalk
Map
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModelGenericFunctionField

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace FFIsoL0c

theorem isIso_stalkSpecializes_of_eq {X : TopCat.{u}} (P : TopCat.Presheaf CommRingCat.{u} X)
    {x y : X} (e : x = y) (h : x ⤳ y) : IsIso (P.stalkSpecializes h) := by
  have he : P.stalkSpecializes h = eqToHom (congrArg P.stalk e.symm) := by
    cases e
    exact P.stalkSpecializes_refl x
  rw [he]
  infer_instance

end FFIsoL0c

end AlgebraicCurves.Models.Proofs.CurveModelGenericFunctionField

section PublicStatement

universe u v
open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicCurve
open _root_.AlgebraicCurves.Models.Proofs.CurveModelGenericFunctionField

namespace AlgebraicCurve.CurveModel

open _root_.AlgebraicCurves.Models.Proofs.CurveModelGenericFunctionField.FFIsoL0c in
theorem apply_genericPoint_eq_and_nonempty_algEquiv_functionField_of_isIso_stalkMap
    (k : Type u) [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k)) [IsIntegral C]
    {F : Type v} [Field F] [Algebra k F] (M : AlgebraicCurve.CurveModel k F)
    (ν : M.C ⟶ C) (hν : ν ≫ c = M.toBase)
    (hbir : IsIso (ν.stalkMap (genericPoint M.C))) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ν.base (genericPoint M.C) = genericPoint C ∧ Nonempty (F ≃ₐ[k] C.functionField) := by
  intro baseAlgebra
  have dominantIff := tfae_isDominant_of_isIntegral ν
  have hinjective : ∃ x : M.C, Function.Injective (ν.stalkMap x) :=
    ⟨genericPoint M.C, (ConcreteCategory.bijective_of_isIso
      (ν.stalkMap (genericPoint M.C))).1⟩
  have : IsDominant ν := (dominantIff.out 1 5).mpr hinjective
  have hη := (dominantIff.out 1 2).mp (inferInstance : IsDominant ν)
  refine ⟨hη, ⟨?_⟩⟩
  let hd : DenseRange ν := ν.denseRange
  have hbij : Function.Bijective (ν.denseFieldMap hd) := by
    unfold Scheme.Hom.denseFieldMap AlgebraicGeometry.functionFieldMap
    exact ConcreteCategory.bijective_of_isIso _
  let : Algebra k M.C.functionField := M.functionFieldAlgebra
  let e : C.functionField ≃ₐ[k] M.C.functionField :=
    AlgEquiv.ofCommutes (e := RingEquiv.ofBijective (ν.denseFieldMap hd) hbij) fun a => by
      change ν.denseFieldMap hd (baseToFunctionField c a) = baseToFunctionField M.toBase a
      rw [Scheme.Hom.functionFieldMap_baseToFunctionField c ν hd a, hν]
  exact M.ffAlgEquiv.trans e.symm

end AlgebraicCurve.CurveModel

end PublicStatement
end ProofImplementation
