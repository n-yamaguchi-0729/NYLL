/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityCompMulEqMulCompClassifiesRigidifyNorm
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.NormInvModuleKerIso
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual

/-! # Classification of products of rigidified Picard classes -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.NormChange

noncomputable section

namespace JacobianVarieties.Picard.Proofs.NormPointMultiplication.P3aNormAJ

theorem graphImage {R : Type u} [CommRing R] {T C C' : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {c' : C' ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)}
    (π : C' ⟶ C) (hπ : π ≫ c = c') {y : T ⟶ C} {y' : T ⟶ C'}
    (hy : y ≫ c = t) (hy' : y' ≫ c' = t) (eq : y' ≫ π = y) :
    graphOver c' y' hy' ≫ curveChange π hπ t = graphOver c y hy := by
  have fst : curveChange π hπ t ≫ pullback.fst c t = pullback.fst c' t ≫ π :=
    (cartesian c c' t π hπ).w.symm
  apply pullback.hom_ext
  · rw [Category.assoc, fst, ← Category.assoc, graphOver_fst, graphOver_fst, eq]
  · rw [Category.assoc, curveChange_snd, graphOver_snd, graphOver_snd]

/-- Rigidification over a field leaves the underlying line unchanged up to isomorphism. -/
theorem forgetOverField {K : Type u} [Field K] {X : Scheme.{u}}
    (s : Spec (.of K) ⟶ X) (q : X ⟶ Spec (.of K))
    {L : X.Modules} (h : Scheme.Modules.IsInvertible L) :
    Nonempty (Scheme.Modules.rigidify s q L ≅ L) :=
  Scheme.Modules.nonempty_rigidify_iso_of_nonempty_pullback_iso_unit s q L
    (Scheme.Modules.IsInvertible.nonempty_iso_tensorUnit_of_field K _ (h.pullback s))

/-- The norm of a line twisted by an inverse cancels with the norm of the original factor. -/
theorem cancelNorm {X Y : Scheme.{u}} {p : X ⟶ Y} {d : ℕ} (D : Degree p d)
    {L I B : X.Modules} (l : Scheme.Modules.IsInvertible L)
    (i : Scheme.Modules.IsInvertible I) (b : Scheme.Modules.IsInvertible B)
    (eval : Nonempty (I ⊗ B ≅ 𝟙_ X.Modules)) :
    Nonempty (Scheme.Modules.normModule p d (L ⊗ I) ⊗ Scheme.Modules.normModule p d B ≅
      Scheme.Modules.normModule p d L) := by
  have := D.finite
  have := D.flat
  have := D.fp
  obtain ⟨m⟩ := Scheme.Modules.nonempty_normModule_tensor_iso p d D.rank _ _ (l.tensor i) b
  exact ⟨m.symm ≪≫ (Scheme.Modules.normModuleFunctor p d).mapIso
    (α_ L I B ≪≫ whiskerLeftIso L eval.some ≪≫ ρ_ L)⟩

theorem norm_ofPoint_lineBundle {R : Type u} [CommRing R] {K : Type u} [Field K] {C C' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R)) (c' : C' ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
      [IsSeparated c']
    (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [SmoothOfRelativeDimension 1 (pullback.snd c t)] [SmoothOfRelativeDimension 1 (pullback.snd c'
      t)]
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : C, π.finrank y = d)
    (y : Spec (CommRingCat.of K) ⟶ C') (hy : y ≫ c' = t) (x : Spec (CommRingCat.of K) ⟶ C) (hx : x
      ≫ c = t)
    (hyx : y ≫ π = x) :
    Nonempty (Scheme.Modules.normModule (curveChange π hπ t) d
        (RelEffCartierDiv.ofPoint c' y hy).lineBundle ≅
      (RelEffCartierDiv.ofPoint c x hx).lineBundle) := by
  have degree := degreeOnTest π hπ d hd t
  have := degree.finite
  have := degree.flat
  have := degree.fp
  have image := graphImage π hπ hx hy hyx
  have iso := Scheme.Modules.nonempty_normModule_invModule_ker_iso (pullback.snd c t)
    (pullback.snd c' t) (curveChange π hπ t) (curveChange_snd π hπ t) d degree.rank
    ⟨graphOver c' y hy, graphOver_snd c' y hy⟩
  change Nonempty (Scheme.Modules.normModule (curveChange π hπ t) d
      (graphOver c' y hy).ker.invModule ≅ (graphOver c x hx).ker.invModule)
  rw [← image]
  exact iso

end JacobianVarieties.Picard.Proofs.NormPointMultiplication.P3aNormAJ

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormPointMultiplication.P3aNormAJ in
theorem mul_comp_eq_of_classifies_rigidify_normModule_of_ofPoint
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)} [IsSeparated c]
      [IsSeparated c']
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) c'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (h' : RepresentsRelSubPic c' ε'
      (algEquivZeroCut c' ε') D')
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ x : C, π.finrank x = d)
    (N : SchemeHomOver D'.toBase D.toBase)
    (hN : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D'.toBase),
      Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a N)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          (Scheme.Modules.normModule (curveChange π hπ t) d (h'.poincare.pullbackAlong a).L)))
    {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [SmoothOfRelativeDimension 1 (pullback.snd c t)] [SmoothOfRelativeDimension 1 (pullback.snd c'
      t)]
    (y : SchemeHomOver t c') (xb xg : SchemeHomOver t c) (hxb : xb.val =
      (t ≫ ε'.val) ≫ π) (hxg : xg.val
      = y.val ≫ π)
    (a : SchemeHomOver t D'.toBase)
    (ha : Nonempty ((h'.poincare.pullbackAlong a).L ≅
      (RelEffCartierDiv.ofPoint c' y.val y.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c' (t ≫ ε'.val)
          ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε'.property).trans (Category.comp_id
            t)))).idealModule))
    (b g : SchemeHomOver t D.toBase)
    (hb : Nonempty ((h.poincare.pullbackAlong b).L ≅
      (RelEffCartierDiv.ofPoint c xb.val xb.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
          ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id
            t)))).idealModule))
    (hg : Nonempty ((h.poincare.pullbackAlong g).L ≅
      (RelEffCartierDiv.ofPoint c xg.val xg.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
          ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id
            t)))).idealModule)) :
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t
      (NeronModelInfra.schemeHomOverComp a N) b = g := by
  have degree := degreeOnTest π hπ d hd t
  have base : (t ≫ ε'.val) ≫ c' = t := by rw [Category.assoc, ε'.property, Category.comp_id]
  have inv := (RelEffCartierDiv.ofPoint c' (t ≫ ε'.val) base).isInvertible_I_of_smooth_projection
  have pt := (RelEffCartierDiv.ofPoint c' y.val y.property).isInvertible_I_of_smooth_projection
  have cancel := cancelNorm degree pt.isInvertible_invModule inv.isInvertible_module
    inv.isInvertible_invModule inv.isInvertible_module.dual.2
  have image := norm_ofPoint_lineBundle c c' t π hπ d hd y.val y.property xg.val xg.property
    hxg.symm
  have origin := norm_ofPoint_lineBundle c c' t π hπ d hd
    (t ≫ ε'.val) base xb.val xb.property hxb.symm
  have forget := forgetOverField (rigSection c t ε) (pullback.snd c t)
    (degree.line (h'.poincare.pullbackAlong a).isInvertible)
  let source := (hN t a).some ≪≫ forget.some ≪≫
    (Scheme.Modules.normModuleFunctor (curveChange π hπ t) d).mapIso ha.some
  let shift := hb.some ≪≫ whiskerRightIso origin.some.symm _
  apply h.ext_of_iso
  exact ⟨(h.nonempty_pullbackAlong_mul_iso (P := algEquivZeroGroupCut c ε) t (postComp N a) b).some
    ≪≫ (source ⊗ᵢ shift) ≪≫ (α_ _ _ _).symm
    ≪≫ whiskerRightIso (cancel.some ≪≫ image.some) _ ≪≫ hg.some.symm⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-instance]
  TwoChartCech.Sections.M0_moduleA
  TwoChartCech.Sections.M1_module
  TwoChartCech.Cover.A01_algebra
  TwoChartCech.Cover.A0_algebra
  TwoChartCech.Cover.A1_commRing
  TwoChartCech.Cover.A1_algebra
  TwoChartCech.Sections.M01_module
  TwoChartCech.Sections.M0_addCommGroup
  TwoChartCech.Sections.M0_tower
  TwoChartCech.Sections.M01_addCommGroup
  TwoChartCech.Cover.A0_commRing
  TwoChartCech.Sections.M1_tower
  TwoChartCech.Sections.M01_moduleA
  TwoChartCech.Sections.M0_module
  TwoChartCech.Sections.M1_moduleA
  TwoChartCech.Sections.M1_addCommGroup
  TwoChartCech.Cover.A01_commRing
  TwoChartCech.Sections.M01_tower
  CoherentBaseChange.TwoTermComplex.C0_module
  CoherentBaseChange.TwoTermComplex.C0_addCommGroup
  CoherentBaseChange.TwoTermComplex.C1_module
  CoherentBaseChange.TwoTermComplex.C1_addCommGroup
  CoherentBaseChange.TwoTermComplex.C0_free
  CoherentBaseChange.TwoTermComplex.C1_finite
  CoherentBaseChange.TwoTermComplex.C0_finite
  CoherentBaseChange.TwoTermComplex.C1_free
  SheafOfModules.isIso_ihomModelToIhom
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub
open _root_.AlgebraicGeometry.Scheme.IdealSheafData.IdealHom in
attribute [-instance]
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop
open _root_.AlgebraicGeometry.Scheme.IdealSheafData.IdealHom in
attribute [-instance]
  instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop
attribute [-instance]
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero
attribute [-simp]
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app
  AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app
  AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE
  AlgebraicGeometry.Scheme.IdealSheafData.sres_sres
  AlgebraicGeometry.Scheme.IdealSheafData.sres_sresTop
