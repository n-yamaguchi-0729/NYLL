/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverPreimage
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberIsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverHomOverIsFrameOnPullback
public import Nyll.SchemeTheory.CategoryTheory.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverBasicOpenRefinementBasisPushforward
public import Nyll.JacobianVarieties.Picard.Deformation.BasisPushforwardDualNumberThickening
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnNormMapEqOneAddEpsMulTraceSmul
public import Nyll.JacobianVarieties.Picard.Deformation.IsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.JacobianVarieties.Picard.LineBundles.ModulesInvertibleIsoUnit
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClass
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassCechH1ToH1GermEq
public import Nyll.JacobianVarieties.Picard.LineBundles.CrossSectionsIsFrameOn
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermToFunctionFieldInfMemLSpaceOnInterPlacesOf
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermToFunctionFieldMemLSpaceOnPlacesOf
public import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.FunctionFields.FunctionFieldGermTraceEqTraceFunAlongFunctionFieldGerm
public import Nyll.AlgebraicCurves.Places.Restriction.PlacesOfPreimageEqPreimageRestrictAlongPlacesOf
public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1MkEqCechH1ToH1Mk
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.SubPicCondition
public import Nyll.SchemeTheory.Modules.Sections.IhomSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Quasicoherent.TildePullback
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism
public import Nyll.JacobianVarieties.Picard.Deformation.NormCurveChangeDualNumberIsoUnit
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Nyll.AlgebraicCurves.Models.Construction.Transport
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassNatural
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassInjective

/-! # Trace and deformation of the norm over a field -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open Scheme.TwoAffineOpenCover GoodReductionJacobian AlgebraicCurve
open DualNorm

namespace DualNorm

noncomputable section

section
variable {K F E : Type u} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]

/-- Four regular corrections comparing additive cocycles on different covers. -/
private def Corrections (U V W T : Set (Place K F)) (s t : F) : Prop :=
  ∃ a b c d : F, a ∈ lSpaceOn (U ∩ W) (0 : AlgebraicCurve.Divisor K F) ∧
    b ∈ lSpaceOn (U ∩ T) (0 : AlgebraicCurve.Divisor K F) ∧
    c ∈ lSpaceOn (V ∩ W) (0 : AlgebraicCurve.Divisor K F) ∧
    d ∈ lSpaceOn (V ∩ T) (0 : AlgebraicCurve.Divisor K F) ∧
    a = c + s ∧ b = d + s ∧ b = a + t

variable {U V W T : Set (Place K F)}

private theorem Corrections.compare {s t : F} (h : Corrections U V W T s t)
    (left : U ∪ V = Set.univ) (right : W ∪ T = Set.univ)
    (f : ↥(lSpaceOn (U ∩ V) (0 : AlgebraicCurve.Divisor K F)))
    (g : ↥(lSpaceOn (W ∩ T) (0 : AlgebraicCurve.Divisor K F)))
    (hs : s = f.val) (ht : t = g.val) :
    cechH1ToH1 left 0 (Submodule.Quotient.mk f) =
      cechH1ToH1 right 0 (Submodule.Quotient.mk g) := by
  subst s
  subst t
  obtain ⟨a, b, c, d, ha, hb, hc, hd, i, j, k⟩ := h
  exact cechH1ToH1_mk_eq_cechH1ToH1_mk_of_crossSections left right f g a b c d ha hb hc hd i j k

private theorem transfer {φ : F →ₐ[K] E} {hφ : φ.toRingHom.IsIntegral}
    (tr : TraceIntegralAlong φ hφ) {s t : E}
    (h : Corrections (Place.restrictAlong φ hφ ⁻¹' U) (Place.restrictAlong φ hφ ⁻¹' V)
      (Place.restrictAlong φ hφ ⁻¹' W) (Place.restrictAlong φ hφ ⁻¹' T) s t) :
    Corrections U V W T (traceFunAlong φ s) (traceFunAlong φ t) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, i, j, k⟩ := h
  refine ⟨_, _, _, _, traceFunAlong_mem_lSpaceOn tr ha, traceFunAlong_mem_lSpaceOn tr hb,
    traceFunAlong_mem_lSpaceOn tr hc, traceFunAlong_mem_lSpaceOn tr hd, ?_, ?_, ?_⟩
  · rw [i, map_add]
  · rw [j, map_add]
  · rw [k, map_add]
end

private theorem denseOpen {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (p : Y ⟶ X)
    (hp : DenseRange p) (U : X.Opens) [h : Nonempty U] : Nonempty (p ⁻¹ᵁ U : Y.Opens) := by
  refine ⟨⟨genericPoint Y, show p (genericPoint Y) ∈ U from ?_⟩⟩
  rw [p.map_genericPoint_of_denseRange hp]
  obtain ⟨⟨x, hx⟩⟩ := h
  exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, Set.mem_univ _, hx⟩

private local instance meetOpen {X : Scheme.{u}} [IrreducibleSpace X]
    {U V : X.Opens} [a : Nonempty U] [b : Nonempty V] : Nonempty (U ⊓ V : X.Opens) :=
  Set.nonempty_coe_sort.mpr (nonempty_preirreducible_inter U.isOpen V.isOpen
    (Set.nonempty_coe_sort.mp a) (Set.nonempty_coe_sort.mp b))

section
variable {K : Type u} [Field K] {X Y Z : Scheme.{u}} [IsIntegral Z] [IsIntegral Y]
  (e : Z ≅ Y)

private def value {U : Z.Opens} [Nonempty U] (s : Γ(Z, U)) : Y.functionField :=
  functionFieldIsoOfIso e ((Z.germToFunctionField U).hom s)

private theorem value_app {U : Z.Opens} [Nonempty U] [Nonempty (e.inv ⁻¹ᵁ U : Y.Opens)]
    (s : Γ(Z, U)) :
    value e s = (Y.germToFunctionField (e.inv ⁻¹ᵁ U)).hom (e.inv.app U s) :=
  (germToFunctionField_app_eq_of_fromSpecStalk_comp_eq e.inv _
    (fromSpecStalk_comp_inv_eq_specMap_functionFieldIsoOfIso e) U s).symm

private theorem regular (y : Y ⟶ Spec (.of K)) [IsSeparated y] [SmoothOfRelativeDimension 1 y]
    (U V : Z.Opens) [Nonempty U] [Nonempty V] (s : Γ(Z, U ⊓ V)) :
    let _ := (baseToFunctionField y).toAlgebra
    value e s ∈ lSpaceOn (placesOf y (e.inv ⁻¹ᵁ U) ∩ placesOf y (e.inv ⁻¹ᵁ V))
      (0 : AlgebraicCurve.Divisor K Y.functionField) := by
  intro alg
  have : Nonempty (e.inv ⁻¹ᵁ (U ⊓ V) : Y.Opens) :=
    denseOpen e.inv e.inv.denseRange_of_isOpenImmersion _
  rw [value_app]
  have onUnion {A B C : Y.Opens} [Nonempty C] (eq : C = A ⊓ B) (z : Γ(Y, C)) :
      (Y.germToFunctionField C).hom z ∈ lSpaceOn (placesOf y A ∩ placesOf y B)
        (0 : AlgebraicCurve.Divisor K Y.functionField) := by
    subst C
    exact germToFunctionField_inf_mem_lSpaceOn_inter_placesOf y A B z
  exact onUnion (C := e.inv ⁻¹ᵁ (U ⊓ V)) (by rw [Scheme.Hom.preimage_inf]) (e.inv.app _ s)

variable [IsIntegral X] (p : Y ⟶ X) (g : Z ⟶ X) (proj : e.inv ≫ g = p)
  (U : X.Opens) [Nonempty U] [Nonempty (p ⁻¹ᵁ U : Y.Opens)]
  (W : Z.Opens) [Nonempty W] (hW : W = g ⁻¹ᵁ U)

include proj in
private theorem value_pull (φ : X.functionField →+* Y.functionField)
    (h : Y.fromSpecStalk (genericPoint Y) ≫ p =
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X))
    (s : Γ(X, U)) :
    value e (g.appLE U W hW.le s) = φ ((X.germToFunctionField U).hom s) := by
  subst W
  subst p
  have : Nonempty (e.inv ⁻¹ᵁ (g ⁻¹ᵁ U) : Y.Opens) :=
    denseOpen e.inv e.inv.denseRange_of_isOpenImmersion _
  rw [← Scheme.Hom.app_eq_appLE, value_app,
    ← germToFunctionField_app_eq_of_fromSpecStalk_comp_eq _ φ h U, Scheme.Hom.comp_app] ; rfl

include proj in
private theorem value_trace [IsAffineHom p] (x : X ⟶ Spec (.of K)) (y : Y ⟶ Spec (.of K))
    (hp : p ≫ x = y) (hU : IsAffineOpen U) :
    let _ := (baseToFunctionField x).toAlgebra
    let _ := (baseToFunctionField y).toAlgebra
    let _ := (g.appLE U W hW.le).hom.toAlgebra
    ∀ [Module.Free Γ(X, U) Γ(Z, W)] [Module.Finite Γ(X, U) Γ(Z, W)]
      (φ : X.functionField →ₐ[K] Y.functionField)
      (_ : Y.fromSpecStalk (genericPoint Y) ≫ p =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
      (z : Γ(Z, W)),
      (X.germToFunctionField U).hom (Algebra.trace Γ(X, U) Γ(Z, W) z) =
        traceFunAlong φ (value e z) := by
  subst p
  subst W
  rw [← Scheme.Hom.app_eq_appLE]
  intro ax ay alg free finite φ square z
  let _ := ((e.inv ≫ g).app U).hom.toAlgebra
  let i : Γ(Z, g ⁻¹ᵁ U) ≃ₐ[Γ(X, U)] Γ(Y, (e.inv ≫ g) ⁻¹ᵁ U) :=
    AlgEquiv.ofCommutes (asIso (e.inv.app (g ⁻¹ᵁ U))).commRingCatIsoToRingEquiv (fun t => by
        change e.inv.app _ (g.app U t) = (e.inv ≫ g).app U t
        rw [Scheme.Hom.comp_app]
        rfl)
  have : Module.Free Γ(X, U) Γ(Y, (e.inv ≫ g) ⁻¹ᵁ U) := Module.Free.of_equiv i.toLinearEquiv
  have : Module.Finite Γ(X, U) Γ(Y, (e.inv ≫ g) ⁻¹ᵁ U) := Module.Finite.equiv i.toLinearEquiv
  have : Nonempty (e.inv ⁻¹ᵁ (g ⁻¹ᵁ U) : Y.Opens) :=
    denseOpen e.inv e.inv.denseRange_of_isOpenImmersion _
  rw [value_app, ← Algebra.trace_eq_of_algEquiv i z]
  exact germToFunctionField_trace_eq_traceFunAlong_germToFunctionField x y _ hp U hU φ square (i z)

end

section
variable {K : Type u} [Field K] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K))
  [IsIntegral Y] [IsIntegral (pullback y (specMap K K))]

private abbrev projIso := asIso (pullback.fst y (specMap K K))

private abbrev framed (A : Y.TwoAffineOpenCover)
    (L : (pullback y (specMap K (DualNumber K))).Modules) (t : (deformationCharts K A y).A01) :=
  ∃ (a : Γ(L, (A.pullback y (DualNumber K)).U0)) (b : Γ(L, (A.pullback y (DualNumber K)).U1)),
    Scheme.Modules.IsFrameOn a (A.pullback y (DualNumber K)).U0 ∧
    Scheme.Modules.IsFrameOn b (A.pullback y (DualNumber K)).U1 ∧ transitionEquation y K A L a b t

private theorem compare_frames [IsProper y] [SmoothOfRelativeDimension 1 y]
    (A B : Y.TwoAffineOpenCover)
    [Nonempty (A.pullback y K).U0] [Nonempty (A.pullback y K).U1]
    [Nonempty (B.pullback y K).U0] [Nonempty (B.pullback y K).U1]
    (L : (pullback y (specMap K (DualNumber K))).Modules)
    (s : (deformationCharts K A y).A01) (t : (deformationCharts K B y).A01)
    (hs : framed y A L s) (ht : framed y B L t) :
    let _ := (baseToFunctionField y).toAlgebra
    let p := (projIso y).inv
    Corrections (placesOf y (p ⁻¹ᵁ (A.pullback y K).U0)) (placesOf y (p ⁻¹ᵁ (A.pullback y K).U1))
      (placesOf y (p ⁻¹ᵁ (B.pullback y K).U0)) (placesOf y (p ⁻¹ᵁ (B.pullback y K).U1))
      (value (projIso y) s) (value (projIso y) t) := by
  intro alg p
  obtain ⟨a, b, ha, hb, sq⟩ := hs
  obtain ⟨u, v, hu, hv, tq⟩ := ht
  obtain ⟨m, n, r, w, i, j, k, -⟩ := exists_crossSections_of_isFrameOn_of_map_eq_oneAddEpsMul_smul
    y K A B L a b s ha hb sq u v t hu hv tq
  let e := projIso y
  let P := A.pullback y K
  let Q := B.pullback y K
  refine ⟨_, _, _, _, regular e y P.U0 Q.U0 m, regular e y P.U0 Q.U1 n,
    regular e y P.U1 Q.U0 r, regular e y P.U1 Q.U1 w, ?_, ?_, ?_⟩
  · unfold value
    rw [germ_sum i, map_add]
  · unfold value
    rw [germ_sum j, map_add]
  · unfold value
    rw [germ_sum k, map_add]

variable {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) (f : Y ⟶ C) (hf : f ≫ c = y)
  (p : Y ⟶ pullback c (specMap K K)) (hp : p ≫ pullback.fst c (specMap K K) = f)

omit [IsIntegral Y] [IsIntegral (pullback y (specMap K K))] in
include hp hf in
private theorem proj_curve :
    (projIso y).inv ≫ curveChange f hf (specMap K K) = p := by
  apply (cancel_mono (pullback.fst c (specMap K K))).mp
  rw [hp, Category.assoc, curveChange_to_curve, ← Category.assoc]
  exact (congrArg (· ≫ f) (projIso y).inv_hom_id).trans (Category.id_comp f)

omit [IsIntegral Y] [IsIntegral (pullback y (specMap K K))] in
omit [IsIntegral Y] [IsIntegral (pullback y (specMap K K))] in
include hp hf in
private theorem source_opens [IsAffineHom f] (V : C.TwoAffineOpenCover) :
    (projIso y).inv ⁻¹ᵁ ((preimageCover f V).pullback y K).U0 = p ⁻¹ᵁ (V.pullback c K).U0 ∧
    (projIso y).inv ⁻¹ᵁ ((preimageCover f V).pullback y K).U1 = p ⁻¹ᵁ (V.pullback c K).U1 := by
  rw [preimageCover_pullback_U0 c y f hf, preimageCover_pullback_U1 c y f hf,
    ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, proj_curve y c f hf p hp]
  exact ⟨rfl, rfl⟩

omit [IsIntegral (pullback y (specMap K K))] in
include hp hf in
private theorem source_ne [IsIntegral (pullback c (specMap K K))] [IsAffineHom f]
    (V : C.TwoAffineOpenCover)
    [h : Nonempty ((V.pullback c K).U0 ⊓ (V.pullback c K).U1 : (pullback c (specMap K K)).Opens)]
    (dense : DenseRange p) :
    Nonempty ((preimageCover f V).pullback y K).U0 ∧
    Nonempty ((preimageCover f V).pullback y K).U1 := by
  obtain ⟨l, r⟩ := source_opens y c f hf p hp V
  let A := (preimageCover f V).pullback y K
  have ne : Nonempty ((projIso y).inv ⁻¹ᵁ (A.U0 ⊓ A.U1) : Y.Opens) := by
    rw [Scheme.Hom.preimage_inf, l, r, ← Scheme.Hom.preimage_inf]
    exact denseOpen p dense _
  obtain ⟨⟨a, ha⟩⟩ := ne
  exact ⟨⟨⟨(projIso y).inv a, ha.1⟩⟩, ⟨⟨(projIso y).inv a, ha.2⟩⟩⟩

end

private theorem unrigidify {K : Type u} [Field K] {X : Scheme.{u}}
    (σ : Spec (.of (DualNumber K)) ⟶ X) (q : X ⟶ Spec (.of (DualNumber K)))
    (N : X.Modules) (hN : Scheme.Modules.IsInvertible N) :
    Nonempty (Scheme.Modules.rigidify σ q N ≅ N) := by
  apply Scheme.Modules.nonempty_rigidify_iso_of_nonempty_pullback_iso_unit
  apply RelPicard.Scheme.Modules.IsInvertible.nonempty_iso_unit_of_dualNumber_of_reduction
    K _ (hN.pullback σ)
  exact AlgebraicGeometry.Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field K _
    ((hN.pullback σ).pullback _)

end
end DualNorm

attribute [local instance] DualNorm.meetOpen

namespace IsDeformationClassMap

theorem exists_cechH1ToH1_germ_eq_traceAlong_of_classifies_normModule_pullback_of_field
    (K : Type u) [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) (ε : SchemeHomOver (𝟙 (Spec (.of
      K))) c)
    [IsIntegral (Limits.pullback c (specMap K K))]
    [IsSeparated (pullback.snd c (specMap K K))]
    [SmoothOfRelativeDimension 1 (pullback.snd c (specMap K K))]
    (hC : ∀ Z : Set C, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    (D : RelativePic0Designation K c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K)) [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension
      1 y]
    (πα πβ : Y ⟶ C) (Hα : πα ≫ c = y) (Hβ : πβ ≫ c = y)
    [IsFinite πα] [Flat πα] [LocallyOfFinitePresentation πα] [IsAffineHom πβ]
    (d : ℕ) (hd : ∀ z, πα.finrank z = d)
    (πα₁ πβ₁ : Y ⟶ Limits.pullback c (specMap K K))
    (hα₁ : πα₁ ≫ pullback.fst c (specMap K K) = πα) (hα₁' : πα₁ ≫ pullback.snd c (specMap K K) = y)
    (hβ₁ : πβ₁ ≫ pullback.fst c (specMap K K) = πβ) (hβ₁' : πβ₁ ≫ pullback.snd c (specMap K K) = y)
    (φ₁ : SchemeHomOver D.toBase D.toBase)
    (hmoduli :
      ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of K))
          (M : RigidifiedLineBundle c ε t) (hM : (algEquivZeroCut c ε).P t M),
        Nonempty ((h.poincare.pullbackAlong
            (NeronModelInfra.schemeHomOverComp (h.classify t M hM) φ₁)).L ≅
          Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
            (Scheme.Modules.normModule (curveChange (c' := y) πα Hα t) d
              ((Scheme.Modules.pullback (curveChange (c' := y) πβ Hβ t)).obj M.L))))
    (𝒲 : C.TwoAffineOpenCover)
    {δ : RigKerDualNumber c ε K → H1StructureSheaf c K 𝒲} (hδ : IsDeformationClassMap c ε K 𝒲 δ)
    (x xr : {x : SchemeHomOver (specMap K (DualNumber K)) D.toBase //
        dualNumberReduction K K ≫ x.val =
          ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one (specMap K
            K)).val})
    (hxr : xr.val.val = x.val.val ≫ φ₁.val)
    (s : ((𝒲.pullback c K).cover (pullback.snd c (specMap K K))).A01)
    (hs : δ (h.kerPointsToRigKer K x) = Submodule.Quotient.mk s) :
    let X' : Scheme.{u} := Limits.pullback c (specMap K K)
    let c' : X' ⟶ Spec (.of K) := pullback.snd c (specMap K K)
    let _ : Algebra K X'.functionField := (AlgebraicCurve.baseToFunctionField c').toAlgebra
    let _ : Algebra K Y.functionField := (AlgebraicCurve.baseToFunctionField y).toAlgebra
    let W : X'.TwoAffineOpenCover := 𝒲.pullback c K
    ∀ [Nonempty (W.U0 ⊓ W.U1 : X'.Opens)]
      (φα φβ : X'.functionField →ₐ[K] Y.functionField),
      (Y.fromSpecStalk (genericPoint Y) ≫ πα₁ =
        Spec.map (CommRingCat.ofHom φα.toRingHom) ≫ X'.fromSpecStalk (genericPoint X')) →
      (Y.fromSpecStalk (genericPoint Y) ≫ πβ₁ =
        Spec.map (CommRingCat.ofHom φβ.toRingHom) ≫ X'.fromSpecStalk (genericPoint X')) →
      ∀ (hφα : φα.toRingHom.IsIntegral) (hφβ : φβ.toRingHom.IsIntegral) (htrα : TraceIntegralAlong
        φα hφα)
      (hW : AlgebraicCurve.placesOf c' W.U0 ∪ AlgebraicCurve.placesOf c' W.U1 = Set.univ)
      (hsr : (X'.germToFunctionField (W.U0 ⊓ W.U1)).hom s ∈
        AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c' W.U0 ∩ AlgebraicCurve.placesOf c' W.U1)
          (0 : AlgebraicCurve.Divisor K X'.functionField)),
      ∃ (sr : ((𝒲.pullback c K).cover (pullback.snd c (specMap K K))).A01)
        (hsrr : (X'.germToFunctionField (W.U0 ⊓ W.U1)).hom sr ∈
          AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c' W.U0 ∩ AlgebraicCurve.placesOf c'
            W.U1)
            (0 : AlgebraicCurve.Divisor K X'.functionField))
        (x' : AlgebraicCurve.cechH1 ((AlgebraicCurve.Place.restrictAlong φα hφα) ⁻¹'
          AlgebraicCurve.placesOf c' W.U0)
          ((AlgebraicCurve.Place.restrictAlong φα hφα) ⁻¹' AlgebraicCurve.placesOf c' W.U1)
          (0 : AlgebraicCurve.Divisor K Y.functionField)),
        δ (h.kerPointsToRigKer K xr) = Submodule.Quotient.mk sr ∧
        AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ φα hφα hW) 0
          x' =
          AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ φβ hφβ hW)
            0
            (AlgebraicCurve.cechH1.pullbackAlong φβ hφβ _ _
              (Submodule.Quotient.mk ⟨(X'.germToFunctionField (W.U0 ⊓ W.U1)).hom s, hsr⟩)) ∧
        AlgebraicCurve.cechH1ToH1 hW 0
            (Submodule.Quotient.mk ⟨(X'.germToFunctionField (W.U0 ⊓ W.U1)).hom sr, hsrr⟩) =
          AlgebraicCurve.cechH1ToH1 hW 0 (AlgebraicCurve.cechH1.traceAlong φα hφα htrα _ _ x') := by
  intro X cX ax ay W ne α β sqα sqβ ia ib tr cov reg
  have : IsIntegral C := IsIntegral.of_isIso (pullback.fst c (specMap K K))
  have : IsIntegral (pullback y (specMap K K)) := isIntegral_pullback_specMap_self y
  have : IsAffineHom πα₁ := MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated)
    πα₁ (pullback.fst c (specMap K K)) inferInstance (by rw [hα₁]; infer_instance)
  have proper (p : Y ⟶ X) (hp : p ≫ cX = y) : UniversallyClosed p :=
    MorphismProperty.of_postcomp (W := @UniversallyClosed) (W' := @IsSeparated)
      p cX inferInstance (by rw [hp]; infer_instance)
  have : UniversallyClosed πα₁ := proper πα₁ hα₁'
  have : UniversallyClosed πβ₁ := proper πβ₁ hβ₁'
  have da := (canonicalOfSquare πα₁ α.toRingHom sqα).choose
  have db := (canonicalOfSquare πβ₁ β.toRingHom sqβ).choose
  have pa := placesOf_preimage_eq_preimage_restrictAlong_placesOf cX y πα₁ α ia sqα
  have pb := placesOf_preimage_eq_preimage_restrictAlong_placesOf cX y πβ₁ β ib sqβ
  obtain ⟨V, l, r, basis, basis'⟩ := adapted c y πα Hα hC 𝒲 hd
  let Z := V.pullback c K
  have : Nonempty Z.U0 := Set.nonempty_coe_sort.mpr l
  have : Nonempty Z.U1 := Set.nonempty_coe_sort.mpr r
  obtain ⟨a₀, a₁⟩ := source_ne y c πα Hα πα₁ hα₁ 𝒲 da
  obtain ⟨b₀, b₁⟩ := source_ne y c πβ Hβ πβ₁ hβ₁ 𝒲 db
  obtain ⟨v₀, v₁⟩ := source_ne y c πα Hα πα₁ hα₁ V da
  let A := preimageCover πα 𝒲
  let B := preimageCover πβ 𝒲
  let T := preimageCover πα V
  let p := homOver c y πα Hα K V
  let q := homOver c y πβ Hβ K 𝒲
  let q' := homOver c y πβ Hβ (DualNumber K) 𝒲
  let i := projIso y
  let U := Z.U0 ⊓ Z.U1
  let D₀ := (T.pullback y K).U0 ⊓ (T.pullback y K).U1
  have pre : D₀ = p.hom ⁻¹ᵁ U := by
    unfold U
    rw [Scheme.Hom.preimage_inf]
    exact congrArg₂ (· ⊓ ·) (preimageCover_pullback_U0 c y πα Hα K V)
      (preimageCover_pullback_U1 c y πα Hα K V)
  let _ : Algebra (deformationCharts K V c).A01 (deformationCharts K T y).A01 :=
    (p.hom.appLE U D₀ p.inf_le).hom.toAlgebra
  obtain ⟨basisU, -⟩ := basis.choose_spec U inf_le_left
  obtain ⟨free, finite, -⟩ := overlap p.hom U D₀ pre basisU
  have : Module.Free (deformationCharts K V c).A01 (deformationCharts K T y).A01 := free
  have : Module.Finite (deformationCharts K V c).A01 (deformationCharts K T y).A01 := finite
  let M := h.kernelRepresentative K x.val x.property
  let N := h.kernelRepresentative K xr.val xr.property
  let L := (Scheme.Modules.pullback q'.hom).obj M.val.L
  have line : Scheme.Modules.IsInvertible L := M.val.isInvertible.pullback _
  let red := dualNumberReductionOver K K
  have trivial : Nonempty ((Scheme.Modules.pullback (baseChangeSnd y red)).obj L ≅
      SheafOfModules.unit.{u} (pullback y (specMap K K)).ringCatSheaf) :=
    ⟨Stacks.Cech.pullbackSquareIso (baseChangeSnd c red) q'.hom q.hom (baseChangeSnd y red)
      (curveChange_baseChangeSnd πβ Hβ red).symm M.val.L ≪≫
      (Scheme.Modules.pullback q.hom).mapIso M.property.some ≪≫ Scheme.Modules.pullbackUnitIso _⟩
  have frames := fun P =>
    exists_isFrameOn_and_map_eq_oneAddEpsMul_smul_of_nonempty_pullback_iso_unit
    y K P L line trivial
  obtain ⟨a, b, t, ha, hb, ab⟩ := frames T
  obtain ⟨u, v, z, hu, hv, uv⟩ := frames A
  obtain ⟨m, n, hm, hn, mn⟩ := hδ.frames_for_representative M s hs
  obtain ⟨w, w', hw, hw', ww⟩ :=
    q'.exists_isFrameOn_pullback_of_map_eq_smul M.val.L m n hm hn _ mn
  rw [map01_oneAddEpsMul q q' (isPullback_thickening c y πβ Hβ K 𝒲).w rfl] at ww
  have fixed : framed y A L z := ⟨u, v, hu, hv, uv⟩
  have first := compare_frames y A B L z (q.map01 s) fixed ⟨w, w', hw, hw', ww⟩
  have second := compare_frames y A T L z t fixed ⟨a, b, ha, hb, ab⟩
  obtain ⟨la, ra⟩ := source_opens y c πα Hα πα₁ hα₁ 𝒲
  obtain ⟨lb, rb⟩ := source_opens y c πβ Hβ πβ₁ hβ₁ 𝒲
  obtain ⟨lt, rt⟩ := source_opens y c πα Hα πα₁ hα₁ V
  have mz := regular i y (A.pullback y K).U0 (A.pullback y K).U1 z
  dsimp only [A, B, T, i] at first second mz
  rw [la, ra, lb, rb, pa, pa, pb, pb] at first
  rw [la, ra, lt, rt, pa, pa, pa, pa] at second
  rw [la, ra, pa, pa] at mz
  have pulled : value i (q.map01 s) = β ((X.germToFunctionField (W.U0 ⊓ W.U1)).hom s) := by
    have : Nonempty (πβ₁ ⁻¹ᵁ (W.U0 ⊓ W.U1) : Y.Opens) := denseOpen πβ₁ db _
    have inv : (B.pullback y K).U0 ⊓ (B.pullback y K).U1 = q.hom ⁻¹ᵁ (W.U0 ⊓ W.U1) := by
      rw [Scheme.Hom.preimage_inf]
      exact congrArg₂ (· ⊓ ·) (preimageCover_pullback_U0 c y πβ Hβ K 𝒲)
        (preimageCover_pullback_U1 c y πβ Hβ K 𝒲)
    exact value_pull i πβ₁ q.hom (proj_curve y c πβ Hβ πβ₁ hβ₁) _ _ inv β.toRingHom sqβ s
  let g := Algebra.trace (deformationCharts K V c).A01 (deformationCharts K T y).A01 t
  have traced : (X.germToFunctionField U).hom g = traceFunAlong α (value i t) := by
    have : Nonempty (πα₁ ⁻¹ᵁ U : Y.Opens) := denseOpen πα₁ da _
    let _ : Algebra Γ(X, U) Γ(pullback y (specMap K K), D₀) :=
      (p.hom.appLE U D₀ p.inf_le).hom.toAlgebra
    have : Module.Free Γ(X, U) Γ(pullback y (specMap K K), D₀) := free
    have : Module.Finite Γ(X, U) Γ(pullback y (specMap K K), D₀) := finite
    exact value_trace i πα₁ p.hom (proj_curve y c πα Hα πα₁ hα₁) U D₀ pre cX y hα₁'
      Z.isAffineOpen_inf α sqα t
  -- Recover the representative of the norm class on the auxiliary cover.
  let τ := specMap K (DualNumber K)
  let F := curveChange πα Hα τ
  let Q := Scheme.Modules.normModule F d L
  have invQ : Scheme.Modules.IsInvertible Q :=
    line.normModule (curveChange πα Hα τ) d (NormChange.finrank_mapT c y τ πα Hα hd)
  have inCut : (algEquivZeroCut c ε).P τ M.val :=
    (algEquivZeroCut c ε).pullback_mem _ _ x.val _ h.poincare_mem
  have equation : NeronModelInfra.schemeHomOverComp (h.classify τ M.val inCut) φ₁ = xr.val := by
    rw [← h.classify_unique τ M.val inCut x.val ⟨Iso.refl M.val.L⟩]
    exact Subtype.ext hxr.symm
  have classified := hmoduli _ τ M.val inCut
  rw [equation] at classified
  let j : Q ≅ N.val.L := ((unrigidify (rigSection c τ ε) (pullback.snd c τ) Q invQ).some).symm ≪≫
    classified.some.symm
  obtain ⟨r₀, r₁, hr₀, hr₁, rEq⟩ := trace_frames c y πα Hα V basis basis' L a b ha hb t ab
  obtain ⟨δ', spec⟩ := exists_isDeformationClassMap c ε K V
  have cls : δ' (h.kerPointsToRigKer K xr) = Submodule.Quotient.mk g :=
    spec N _ _ g (hr₀.map_iso j) (hr₁.map_iso j) (map_overlap_equation j.hom rEq)
  obtain ⟨sr, rep⟩ := Submodule.Quotient.mk_surjective _ (δ (h.kerPointsToRigKer K xr))
  have cover : placesOf cX Z.U0 ∪ placesOf cX Z.U1 = Set.univ := by
    rw [← placesOf_sup, Z.sup_eq_top, ← W.sup_eq_top, placesOf_sup]
    exact cov
  have ms := germToFunctionField_inf_mem_lSpaceOn_inter_placesOf cX W.U0 W.U1 sr
  have mg := germToFunctionField_inf_mem_lSpaceOn_inter_placesOf cX Z.U0 Z.U1 g
  refine ⟨sr, ms, Submodule.Quotient.mk ⟨_, mz⟩, rep.symm, ?_, ?_⟩
  · rw [cechH1.pullbackAlong_mk]
    exact first.compare (preimage_restrictAlong_union_eq_univ α ia cov)
      (preimage_restrictAlong_union_eq_univ β ib cov) ⟨_, mz⟩
      (lSpaceOnZero.pullbackAlong β ib _ _ ⟨_, reg⟩) rfl pulled
  · rw [cechH1.traceAlong_mk]
    refine (cechH1ToH1_germ_eq_of_two_covers c ε K 𝒲 V hδ spec _ sr g rep.symm cls cov cover
      ms mg).trans ?_
    exact ((transfer tr second).compare cov cover
      (lSpaceOnZero.traceAlong α ia tr _ _ ⟨_, mz⟩) ⟨_, mg⟩ rfl traced.symm).symm

end IsDeformationClassMap

end AlgebraicGeometry.RelPicard
