/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints

/-! Transporting points of the kernel to rigidified bundles. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian SmoothProperCurve

namespace RigKerDualNumber

theorem kerPointsToRigKer_baseTransport
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (ε : SchemeHomOver (𝟙 _) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]
    (x : { x : SchemeHomOver (specMap R (DualNumber B)) D.toBase //
      dualNumberReduction R B ≫ x.val =
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one
          (specMap R B)).val })
    (x' : { x' : SchemeHomOver (specMap R' (DualNumber B)) (D.baseChange
      R').toBase //
      dualNumberReduction R' B ≫ x'.val =
        ((RepresentsRelSubPic.relativeGroupLaw
          (P := algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)) h').one
          (specMap R' B)).val })
    (hxx' : x'.val.val ≫ pullback.fst D.toBase (specMap R R') = x.val.val) :
    RigKerDualNumber.baseTransport R' c ε B (h.kerPointsToRigKer B x) =
      h'.kerPointsToRigKer B x' := by
  let π : SchemeHomOver ((D.baseChange R').toBase ≫ specMap R R') D.toBase :=
    ⟨pullback.fst _ _, pullback.condition⟩
  let a := BaseTransport.idOver (tower_dualNumber (R := R) R' B)
  let y := BaseChange.overR (R := R) R' x'.val
  have same : postComp π y = postComp x.val a :=
    Subtype.ext (hxx'.trans (Category.id_comp _).symm)
  let comparison := h.poincare.pullbackAlongPullbackAlongIso π y ≪≫
    eqToIso (congrArg (fun f => (h.poincare.pullbackAlong f).L) same) ≪≫
    (h.poincare.pullbackAlongPullbackAlongIso x.val a).symm
  let i := BaseTransport.BaseChange.ofR_pullbackAlong_iso c ε R' x'.val (h.poincare.pullbackAlong π)
  let F := Scheme.Modules.pullback (baseChangeSnd (baseChange R c R') x'.val)
  let G := Scheme.Modules.pullback (BaseChange.κ c R' (specMap R' (DualNumber B))).hom
  apply Eq.symm
  refine Quotient.sound (?_ : Nonempty (_ ≅ _))
  exact hP.map fun j => F.mapIso j ≪≫ i ≪≫ G.mapIso comparison

end RigKerDualNumber

end AlgebraicGeometry.RelPicard
