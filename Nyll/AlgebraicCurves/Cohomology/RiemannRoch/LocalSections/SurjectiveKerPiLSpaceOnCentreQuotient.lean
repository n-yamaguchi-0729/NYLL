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
public import Nyll.AlgebraicCurves.Models.Charts.FiniteIntegralClosureSections
public import Nyll.AlgebraicCurves.Models.Points.SurjectiveEqGenericPointOrIsClosedSingleton
public import Nyll.AlgebraicCurves.FunctionFields.SurjectiveKerPiSpanMulQuotient
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.LSpaceOnSetOfCentreEqSpanIntegralClosure
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.LSpaceOnSetOfCentreEqSpanIntegralClosureMul
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # The normalization quotient over an affine chart

Compute the restriction sequence after identifying both the chart and its
local spaces with the corresponding integral closures. Keeping the inclusion
as an argument allows these identifications to be used under the quotient.
-/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace AlgebraicCurve

/-- Closed points lying in the chart. -/
abbrev ChartClosedPoints {C : Scheme.{u}} (U : C.Opens) :=
  {z : C // z ∈ U ∧ IsClosed ({z} : Set C)}

/-- Exactness and finiteness for a family of local overrings on a chart. -/
abbrev chartNormalizationExact {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C]
    [Algebra k C.functionField] (U : C.Opens) (hU : genericPoint C ∈ U)
    (B : Submodule k C.functionField) (L : ChartClosedPoints U → Submodule k C.functionField)
    (inc : ∀ z, B ≤ L z) : Prop :=
  let I := fun z : ChartClosedPoints U =>
    (Submodule.span k (Set.range (algebraMap (C.presheaf.stalk z.val) C.functionField))).comap
      (L z).subtype
  let Q := fun z => ↥(L z) ⧸ I z
  let φ : B →ₗ[k] ((z : ChartClosedPoints U) → Q z) :=
    LinearMap.pi fun z => (I z).mkQ.comp (Submodule.inclusion (inc z))
  Function.Surjective φ ∧
    LinearMap.ker φ =
      (Submodule.span k (Set.range (C.presheaf.germ U (genericPoint C) hU).hom)).comap B.subtype ∧
    {z | Nontrivial (Q z)}.Finite ∧ ∀ z, FiniteDimensional k (Q z)

theorem surjective_and_ker_pi_lSpaceOn_centre_quotient_of_isAffineOpen
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c]
    (hK : let := (AlgebraicCurve.baseToFunctionField c).toAlgebra; IsCurveOver k C.functionField)
    {F : Type v} [Field F] [Algebra k F] (M : AlgebraicCurve.CurveModel k F)
    (ν : M.C ⟶ C) (hν : ν ≫ c = M.toBase) (hbir : IsIso (ν.stalkMap (genericPoint M.C)))
    (U : C.Opens) (hUaff : IsAffineOpen U) (hU : genericPoint C ∈ U) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    chartNormalizationExact U hU (lSpaceOn (centresOn k U) 0)
      (fun z => lSpaceOn (stalkCentres k z.val) 0)
      (fun z => lSpaceOn_anti (S₁ := centresOn k U) (fun _ hv => ⟨z.val, z.property.1, hv⟩) 0) := by
  let := (baseToFunctionField c).toAlgebra
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have points :=
    (CurveModel.surjective_and_eq_genericPoint_or_isClosed_singleton_of_isIso_stalkMap
      k c M ν hν hbir).2
  let B := integralClosure Γ(C, U) C.functionField
  have finite : Module.Finite Γ(C, U) B :=
    CurveModel.finite_integralClosure_sections_of_isIso_stalkMap k c M ν hν hbir U hUaff
  have stalks : (fun z : ChartClosedPoints U => lSpaceOn (stalkCentres k z.val) 0) =
      fun z => Submodule.span k ((B : Set C.functionField) *
        Set.range (algebraMap (C.presheaf.stalk z.val) C.functionField)) :=
    funext fun z => lSpaceOn_setOf_centre_eq_span_integralClosure_mul
      k c hK U hUaff z.val z.property.1
  suffices ∀ inc, chartNormalizationExact U hU (lSpaceOn (centresOn k U) 0)
      (fun z => lSpaceOn (stalkCentres k z.val) 0) inc from
    this (fun z => lSpaceOn_anti (S₁ := centresOn k U) (fun _ hv => ⟨z.val, z.property.1, hv⟩) 0)
  let exactFor (L : ChartClosedPoints U → Submodule k C.functionField) :=
    ∀ inc, chartNormalizationExact U hU (lSpaceOn (centresOn k U) 0) L inc
  change exactFor (fun z => lSpaceOn (stalkCentres k z.val) 0)
  rw [stalks]
  unfold exactFor
  rw [ lSpaceOn_setOf_exists_centre_eq_span_integralClosure k c hK U hUaff]
  exact fun _ => surjective_and_ker_pi_span_mul_quotient_of_finite k c points U hUaff hU B finite

end AlgebraicCurve
