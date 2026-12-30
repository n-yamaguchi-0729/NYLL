/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RingTheory.RingHom.Integral
public import Mathlib.Topology.Irreducible
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.RingTheory.Localization.RationalLocalization
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.BaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Schemes.RigidifiedLineBundleOfInvertible
public import Nyll.SchemeTheory.Modules.Norm.NormModule
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverKaehler
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SerrePairingInt
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.PicardRepresentabilityBaseChange
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberUniqueKerPointBaseChangeCompFstEq
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberKerPointsToRigKerBaseTransport
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClass
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationNormTraceField
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassApplyBaseTransportEqH1baseChangeMap
public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackIsoRigidifyNormBaseChange
public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1CorrH1PullbackSpecMapSelf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

/-! # Trace comparison for the differential of the norm map -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian Scheme.TwoAffineOpenCover AlgebraicCurve DualNorm

namespace IsDeformationClassMap

/-- Lift both branches through the neutral scalar extension. -/
private theorem self_lift {k : Type u} [Field k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) (y : Y ⟶ Spec (.of k)) (p : Y ⟶ X) (e : p ≫ c = y) :
    ∃ q : Y ⟶ pullback c (specMap k k),
      q ≫ pullback.fst c (specMap k k) = p ∧ q ≫ pullback.snd c (specMap k k) = y := by
  have compat : p ≫ c = y ≫ specMap k k := by
    simp only [e, specMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
      Category.comp_id]
  exact ⟨pullback.lift p y compat, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

private theorem lifted_square {A B T : Scheme.{u}} (p : A ⟶ B) [Mono p]
    {u v : T ⟶ A} {x y : T ⟶ B} {F : A ⟶ A} {f : B ⟶ B}
    (hu : u ≫ p = x) (hv : v ≫ p = y) (h : y = x ≫ f) (comm : F ≫ p = p ≫ f) :
    v = u ≫ F := by
  apply (cancel_mono p).mp
  rw [hv, h, Category.assoc, comm, ← Category.assoc, hu]

/-- Descend the trace calculation over a field through its identity base change. -/
private theorem trace_of_base_change
    (K : Type u) [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (.of K)) (ε : SchemeHomOver (𝟙 (Spec (.of
      K))) c)
    [IsIntegral C] [IsSeparated c] [SmoothOfRelativeDimension 1 c]
    (hC : ∀ Z : Set C, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    (D : RelativePic0Designation K c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K)) [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension
      1 y]
    (πα πβ : Y ⟶ C) (Hα : πα ≫ c = y) (Hβ : πβ ≫ c = y)
    [IsFinite πα] [Flat πα] [LocallyOfFinitePresentation πα] [IsAffineHom πβ]
    (d : ℕ) (hd : ∀ z, πα.finrank z = d)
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
    (s : (𝒲.cover c).A01) (z : (𝒲.structureSheafSections c).H1)
    (hs : δ (h.kerPointsToRigKer K x) =
      Submodule.Quotient.mk ((HomOver.baseChange 𝒲 c K).map01 s))
    (compare : H1baseChangeMap 𝒲 c K z = δ (h.kerPointsToRigKer K xr)) :
    let _ := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    let _ := (AlgebraicCurve.baseToFunctionField y).toAlgebra
    ∀ [Nonempty (𝒲.U0 ⊓ 𝒲.U1 : C.Opens)]
      (φα φβ : C.functionField →ₐ[K] Y.functionField)
      (_hφπα : Y.fromSpecStalk (genericPoint Y) ≫ πα =
        Spec.map (CommRingCat.ofHom φα.toRingHom) ≫ C.fromSpecStalk (genericPoint C))
      (_hφπβ : Y.fromSpecStalk (genericPoint Y) ≫ πβ =
        Spec.map (CommRingCat.ofHom φβ.toRingHom) ≫ C.fromSpecStalk (genericPoint C))
      (hφα : φα.toRingHom.IsIntegral) (hφβ : φβ.toRingHom.IsIntegral) (htrα : TraceIntegralAlong φα
        hφα)
      (hW : AlgebraicCurve.placesOf c 𝒲.U0 ∪ AlgebraicCurve.placesOf c 𝒲.U1 = Set.univ)
      (hsr : (C.germToFunctionField (𝒲.U0 ⊓ 𝒲.U1)).hom s ∈
        AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c 𝒲.U0 ∩ AlgebraicCurve.placesOf c 𝒲.U1)
          (0 : AlgebraicCurve.Divisor K C.functionField)),
      ∃ (sr : (𝒲.cover c).A01)
        (hsrr : (C.germToFunctionField (𝒲.U0 ⊓ 𝒲.U1)).hom sr ∈
          AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c 𝒲.U0 ∩ AlgebraicCurve.placesOf c
            𝒲.U1)
            (0 : AlgebraicCurve.Divisor K C.functionField))
        (x' : AlgebraicCurve.cechH1 ((AlgebraicCurve.Place.restrictAlong φα hφα) ⁻¹'
          AlgebraicCurve.placesOf c 𝒲.U0)
          ((AlgebraicCurve.Place.restrictAlong φα hφα) ⁻¹' AlgebraicCurve.placesOf c 𝒲.U1)
          (0 : AlgebraicCurve.Divisor K Y.functionField)),
        z = Submodule.Quotient.mk sr ∧
        AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ φα hφα hW) 0
          x' =
          AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ φβ hφβ hW)
            0
            (AlgebraicCurve.cechH1.pullbackAlong φβ hφβ _ _
              (Submodule.Quotient.mk ⟨(C.germToFunctionField (𝒲.U0 ⊓ 𝒲.U1)).hom s, hsr⟩)) ∧
        AlgebraicCurve.cechH1ToH1 hW 0
            (Submodule.Quotient.mk ⟨(C.germToFunctionField (𝒲.U0 ⊓ 𝒲.U1)).hom sr, hsrr⟩) =
          AlgebraicCurve.cechH1ToH1 hW 0 (AlgebraicCurve.cechH1.traceAlong φα hφα htrα _ _ x') := by
  intro kC kY ne α β a b ia ib tr cov reg
  have : IsIntegral (pullback c (specMap K K)) := isIntegral_pullback_specMap_self c
  obtain ⟨p', pp, py⟩ := self_lift c y πα Hα
  obtain ⟨q', qq, qy⟩ := self_lift c y πβ Hβ
  refine cechH1ToH1_corrH1_of_pullback_specMap_self K c 𝒲 y πα πβ Hα Hβ p' q' pp qq
    s z ?_ α β a b ia ib tr cov reg
  intro ne' α' β' sqα sqβ ia' ib' tr' cov' reg'
  obtain ⟨sr, hsr, t, heq, result⟩ :=
    exists_cechH1ToH1_germ_eq_traceAlong_of_classifies_normModule_pullback_of_field
      K c ε hC D h y πα πβ Hα Hβ d hd p' q' pp py qq qy φ₁ hmoduli 𝒲 hδ x xr hxr _
      hs α' β' sqα sqβ ia' ib' tr' cov' reg'
  exact ⟨sr, hsr, t, compare.trans heq, result⟩

theorem exists_cechH1ToH1_germ_eq_traceAlong_of_classifies_normModule_pullback_of_mono
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c)
    (K : Type u) [Field K] [Algebra R K]
    [Mono (specMap R K)]
    [IsIntegral (Limits.pullback c (specMap R K))]
    [IsSeparated (pullback.snd c (specMap R K))]
    [SmoothOfRelativeDimension 1 (pullback.snd c (specMap R K))]
    (hC : ∀ Z : Set ↥(Limits.pullback c (specMap R K)), IsClosed Z → Z ≠ Set.univ → Z.Finite)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K)) [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension
      1 y]
    (πα πβ : Y ⟶ C) (Hα : πα ≫ c = y ≫ specMap R K) (Hβ : πβ ≫ c = y ≫ specMap R K)
    [IsFinite (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K))]
    [Flat (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K))]
    [LocallyOfFinitePresentation (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K))]
    [IsAffineHom (pullback.lift πβ y Hβ : Y ⟶ Limits.pullback c (specMap R K))]
    (d : ℕ) (hd : ∀ z, (pullback.lift πα y Hα : Y ⟶ Limits.pullback c (specMap R K)).finrank z = d)
    (φ₁ : SchemeHomOver D.toBase D.toBase)
    (hmoduli :
      ∀ (T : Scheme.{u}) (t' : T ⟶ Spec (.of K))
          (M : RigidifiedLineBundle c ε (t' ≫ specMap R K))
          (hM : (algEquivZeroCut c ε).P (t' ≫ specMap R K) M),
        Nonempty ((h.poincare.pullbackAlong
            (NeronModelInfra.schemeHomOverComp (h.classify (t' ≫ specMap R K) M hM) φ₁)).L ≅
          Scheme.Modules.rigidify (rigSection c (t' ≫ specMap R K) ε) (pullback.snd c (t' ≫ specMap
            R K))
            (Scheme.Modules.normModule (curveChange (c' := y ≫ specMap R K) πα Hα (t' ≫ specMap R
              K)) d
              ((Scheme.Modules.pullback (curveChange (c' := y ≫ specMap R K) πβ Hβ (t' ≫ specMap R
                K))).obj M.L))))
    (𝒲 : C.TwoAffineOpenCover)
    {δ : RigKerDualNumber c ε K → H1StructureSheaf c K 𝒲} (hδ : IsDeformationClassMap c ε K 𝒲 δ)
    (x xr : {x : SchemeHomOver (specMap R (DualNumber K)) D.toBase //
        dualNumberReduction R K ≫ x.val =
          ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one (specMap R
            K)).val})
    (hxr : xr.val.val = x.val.val ≫ φ₁.val)
    (s : ((𝒲.pullback c K).cover (pullback.snd c (specMap R K))).A01)
    (hs : δ (h.kerPointsToRigKer K x) = Submodule.Quotient.mk s) :
    let X' : Scheme.{u} := Limits.pullback c (specMap R K)
    let c' : X' ⟶ Spec (.of K) := pullback.snd c (specMap R K)
    let _ : Algebra K X'.functionField := (AlgebraicCurve.baseToFunctionField c').toAlgebra
    let _ : Algebra K Y.functionField := (AlgebraicCurve.baseToFunctionField y).toAlgebra
    let W : X'.TwoAffineOpenCover := 𝒲.pullback c K
    ∀ [Nonempty (W.U0 ⊓ W.U1 : X'.Opens)]
      (φα φβ : X'.functionField →ₐ[K] Y.functionField),
      (Y.fromSpecStalk (genericPoint Y) ≫ pullback.lift πα y Hα =
        Spec.map (CommRingCat.ofHom φα.toRingHom) ≫ X'.fromSpecStalk (genericPoint X')) →
      (Y.fromSpecStalk (genericPoint Y) ≫ pullback.lift πβ y Hβ =
        Spec.map (CommRingCat.ofHom φβ.toRingHom) ≫ X'.fromSpecStalk (genericPoint X')) →
      ∀ (hφα : φα.toRingHom.IsIntegral) (hφβ : φβ.toRingHom.IsIntegral) (htrα : TraceIntegralAlong
        φα hφα)
      (hW : AlgebraicCurve.placesOf c' W.U0 ∪ AlgebraicCurve.placesOf c' W.U1 = Set.univ)
      (hsr : (X'.germToFunctionField (W.U0 ⊓ W.U1)).hom s ∈
        AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c' W.U0 ∩ AlgebraicCurve.placesOf c' W.U1)
          (0 : AlgebraicCurve.Divisor K X'.functionField)),
      ∃ (sr : ((𝒲.pullback c K).cover (pullback.snd c (specMap R K))).A01)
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
  intro X cX kX kY W ne α β a b ia ib tr cov reg
  let p := pullback.lift πα y Hα
  let q := pullback.lift πβ y Hβ
  have hp : p ≫ cX = y := pullback.lift_snd _ _ _
  have hq : q ≫ cX = y := pullback.lift_snd _ _ _
  obtain ⟨rep, compat⟩ := exists_representsRelSubPic_baseChange R c ε D h K
  obtain ⟨δ', spec⟩ := exists_isDeformationClassMap (SmoothProperCurve.baseChange R c K)
    (SmoothProperCurve.sectionBaseChange K ε) K W
  have liftPoint := RigKerDualNumber.existsUnique_kerPoint_baseChange_comp_fst_eq
    c ε D h K rep compat K
  obtain ⟨u, hu, -⟩ := liftPoint x
  obtain ⟨v, hv, -⟩ := liftPoint xr
  let F : SchemeHomOver (D.baseChange K).toBase (D.baseChange K).toBase :=
    ⟨curveChange φ₁.val φ₁.property (specMap R K),
      curveChange_snd φ₁.val φ₁.property (specMap R K)⟩
  have proj : F.val ≫ pullback.fst D.toBase (specMap R K) =
      pullback.fst D.toBase (specMap R K) ≫ φ₁.val :=
    curveChange_to_curve φ₁.val φ₁.property (specMap R K)
  have square : v.val.val = u.val.val ≫ F.val :=
    lifted_square (pullback.fst D.toBase (specMap R K)) hu hv hxr proj
  have norm :=
    RepresentsRelSubPic.nonempty_poincare_pullbackAlong_iso_rigidify_normModule_baseChange
      c ε K D h rep compat y πα πβ Hα Hβ d hd φ₁ hmoduli F proj hp hq
  have liftClass := RigKerDualNumber.kerPointsToRigKer_baseTransport c ε D h K rep compat K
  have natural := apply_baseTransport_eq_H1baseChangeMap c ε K 𝒲 hδ spec
  have rep_s : δ' (rep.kerPointsToRigKer K u) =
      Submodule.Quotient.mk ((HomOver.baseChange W cX K).map01 s) := by
    rw [← liftClass x u hu, natural, hs]
    rfl
  have compare : H1baseChangeMap W cX K (δ (h.kerPointsToRigKer K xr)) =
      δ' (rep.kerPointsToRigKer K v) := by
    rw [← natural (h.kerPointsToRigKer K xr), liftClass xr v hv]
  exact trace_of_base_change K cX (SmoothProperCurve.sectionBaseChange K ε) hC
    (D.baseChange K) rep y p q hp hq d hd F norm W spec u v square s (δ (h.kerPointsToRigKer K xr))
    rep_s compare α β a b ia ib tr cov reg

end IsDeformationClassMap

end AlgebraicGeometry.RelPicard
