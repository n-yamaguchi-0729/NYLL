module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Models.FunctionFields.ApplyGenericPointEqAlgEquivFunctionField
public import Nyll.AlgebraicCurves.Models.FunctionFields.RangeAlgebraMapFunctionFieldEqIInf
public import Nyll.AlgebraicCurves.Models.LocalGeometry.FiniteIsoStalkMap
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
import StacksFrontier.RingTheory.Nagata.Examples
import StacksFrontier.RingTheory.Nagata.Japanese.N1Criterion
import StacksFrontier.RingTheory.Nagata.Universes

/-!
# Curve Model finite integral Closure sections of is Iso stalk Map
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Models.Proofs.CurveModel_finite_integralClosure_sections_of_isIso_stalkMap
open _root_.AlgebraicCurve.CurveModel

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicCurve

noncomputable section

theorem _root_.AlgebraicCurve.CurveModel.finite_integralClosure_sections_of_isIso_stalkMap
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
      [IsIntegral C] [IsProper c]
    {F : Type v} [Field F] [Algebra k F] (M : AlgebraicCurve.CurveModel k F)
    (ν : M.C ⟶ C) :
    (hν : ν ≫ c = M.toBase) →
    (hbir : IsIso (ν.stalkMap (genericPoint M.C))) →
    (U : C.Opens) → (hUaff : IsAffineOpen U) → [Nonempty U] →
    Module.Finite Γ(C, U) ↥(integralClosure Γ(C, U) C.functionField) := by
  intro _ _ U hUaff _
  let φ : k →+* Γ(C, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appLE ⊤ U le_top).hom
  let : Algebra k Γ(C, U) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(C, U) := by
    change φ.FiniteType
    exact (c.finiteType_appLE (isAffineOpen_top _) hUaff le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  have hNagata : IsNagataRing Γ(C, U) := IsNagataRing.of_finiteType (IsNagataRing.of_field (K := k))
  have hJapanese : IsJapaneseRing Γ(C, U) := MonogenicN1.isJapaneseRing_of_isNagataRing hNagata
  have : IsFractionRing Γ(C, U) C.functionField :=
    functionField_isFractionRing_of_isAffineOpen C U hUaff
  exact module_finite_integralClosure_of_isN1 Γ(C, U) C.functionField
    (hJapanese.finite (FractionRing Γ(C, U)))

end

end AlgebraicCurves.Models.Proofs.CurveModel_finite_integralClosure_sections_of_isIso_stalkMap
end ProofImplementation
