/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Models.Construction.Transport
public import Nyll.JacobianVarieties.Pic0.EquivPointsAddPoincareIsoOfPointPicardRepresentabilityCurveModel
public import Nyll.JacobianVarieties.Picard.Representability.CurveModelPicardRepresentabilityAbelJacobi
public import Nyll.JacobianVarieties.Picard.Representability.UniqueHom
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPostCompMul

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # Classification of points for any representing scheme over an algebraically closed field -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicCurve

namespace AlgebraicCurve.Pic0

theorem
exists_equiv_points_add_and_poincare_iso_ofPoint_of_representsRelSubPic_of_curveModel_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
      [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (D : RelativePic0Designation k c) (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (F : Type u) [Field F] [Algebra k F] [IsCurveOver k F] (hCB : ConstantsAreBase k F)
    (Mdl : CurveModel k F) (e : Mdl.C ≅ C) (he : e.hom ≫ c = Mdl.toBase) :
    ∃ Φ : Pic0 k F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) D.toBase,
      (∀ a b, Φ (a + b) =
        (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) hD).mul _ (Φ a) (Φ
          b)) ∧
      (∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) (Dv : Divisor.degZero (K := k) (F :=
        F)),
        (Dv : Divisor k F) =
          Finsupp.single (Mdl.pointEquivPlace ⟨P.val ≫ e.inv,
            by rw [← he, Category.assoc, e.inv_hom_id_assoc]; exact P.property⟩) 1 -
            Finsupp.single (Mdl.pointEquivPlace ⟨ε.val ≫ e.inv,
              by rw [← he, Category.assoc, e.inv_hom_id_assoc]; exact ε.property⟩) 1 →
        Nonempty ((hD.poincare.pullbackAlong (Φ (Pic0.mk Dv))).L ≅
          (RelEffCartierDiv.ofPoint c P.val P.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint c ε.val
            ε.property).idealModule)) := by
  obtain ⟨Y, model, _, smooth, proper, connected, _⟩ :=
    CurveModel.exists_representsRelSubPic_abelJacobi_of_isAlgClosed k F (Mdl.transport c e he) ε
  let comparison := hD.representableBy.uniqueUpToIso model.representableBy
  let i := (Over.forget _).mapIso comparison
  have overBase : i.hom ≫ Y.toBase = D.toBase := Over.w comparison.hom
  have transfer (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P Y.toBase) :
      P D.toBase := by
    rw [← overBase]
    exact (MorphismProperty.cancel_left_of_respectsIso P i.hom Y.toBase).mpr h
  let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Smooth.{u})
  let := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @GeometricallyConnected.{u})
  exact exists_equiv_points_add_and_poincare_iso_ofPoint_of_representsRelSubPic_of_curveModel
    c ε D hD (transfer @Smooth smooth) (transfer @IsProper proper)
    (transfer @GeometricallyConnected connected) F hCB Mdl e he

end AlgebraicCurve.Pic0
