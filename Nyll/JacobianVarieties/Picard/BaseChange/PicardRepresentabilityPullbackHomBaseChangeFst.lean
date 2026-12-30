/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackIsoRigidifyNormBaseChange
public import Nyll.JacobianVarieties.Picard.Representability.UniqueHom
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback

/-! # Pullback of the Picard morphism and the first projection -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC (fstPoint projectCurve)
open JacobianVarieties.Picard.Proofs.NormPoincareBaseChange.T2Sol (fstPoint_classify toR_mem)

namespace JacobianVarieties.Picard.Proofs.PullbackBaseChange.AlgebraicGeometry.RelPicard.BCAux

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  (f : C' ⟶ C) (hf : f ≫ c = c') (R' : Type u) [CommRing R'] [Algebra R R']
  (hf' : curveChange f hf (specMap R R') ≫ baseChange R c R' = baseChange R c' R')

include hf' in
theorem κ_hom_curveChange {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    (BaseChange.κ c' R' t').hom ≫ curveChange f hf (t' ≫ specMap R R') =
      curveChange (curveChange f hf (specMap R R')) hf' t' ≫ (BaseChange.κ c R' t').hom := by
  exact projectCurve c R' t' (pullback.fst c' (specMap R R')) (BaseChange.κ c' R' t').hom
    (BaseChange.κ_hom_fst c' R' t') (BaseChange.κ_hom_snd c' R' t') f hf _ hf'
    (pullback.lift_fst _ _ _)

include hf' in
theorem curveChange_κ_inv {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R')) :
    curveChange f hf (t' ≫ specMap R R') ≫ (BaseChange.κ c R' t').inv =
      (BaseChange.κ c' R' t').inv ≫ curveChange (curveChange f hf (specMap R R')) hf' t' :=
  by
    rw [Iso.eq_inv_comp, ← Category.assoc, κ_hom_curveChange f hf R' hf', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- Pullback along the curve morphism commutes with restriction of the base. -/
noncomputable def toR_pullbackCurve_iso
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    (hε : ε'.val ≫ f = ε.val)
    (hεbc : (sectionBaseChange R' ε').val ≫ curveChange f hf (specMap R R') =
      (sectionBaseChange R' ε).val)
    {T : Scheme.{u}} {t' : T ⟶ Spec (CommRingCat.of R')}
    (N : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t') :
    (BaseChange.toR c' ε' R' (N.pullbackCurve (curveChange f hf (specMap R R')) hf' hεbc)).L ≅
      ((BaseChange.toR c ε R' N).pullbackCurve f hf hε).L :=
  Stacks.Cech.pullbackSquareIso _ _ _ _ (curveChange_κ_inv f hf R' hf' t').symm N.L

end JacobianVarieties.Picard.Proofs.PullbackBaseChange.AlgebraicGeometry.RelPicard.BCAux

open JacobianVarieties.Picard.Proofs.PullbackBaseChange.AlgebraicGeometry.RelPicard.BCAux
  (toR_pullbackCurve_iso)

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

theorem pullbackHom_baseChange_fst
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    (f : C' ⟶ C) (hf : f ≫ c = c') (hε : ε'.val ≫ f = ε.val)
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')
    (R' : Type u) [CommRing R'] [Algebra R R']
    (hR : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hPR : Nonempty (hR.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    (hR' : RepresentsRelSubPic (baseChange R c' R') (sectionBaseChange R' ε')
      (algEquivZeroCut (baseChange R c' R') (sectionBaseChange R' ε')) (D'.baseChange R'))
    (hPR' : Nonempty (hR'.poincare.L ≅ (BaseChange.ofR c' ε' R'
      (h'.poincare.pullbackAlong ⟨pullback.fst D'.toBase (specMap R R'), pullback.condition⟩)).L))
    (hf' : curveChange f hf (specMap R R') ≫ baseChange R c R' = baseChange R c' R')
    (hεbc : (sectionBaseChange R' ε').val ≫ curveChange f hf (specMap R R') =
      (sectionBaseChange R' ε).val) :
    (RepresentsRelSubPic.pullbackHom (curveChange f hf (specMap R R')) hf' hεbc hR hR').val ≫
        pullback.fst D'.toBase (specMap R R') =
      pullback.fst D.toBase (specMap R R') ≫
        (RepresentsRelSubPic.pullbackHom f hf hε h h').val := by
  let t := (D.baseChange R').toBase
  let M := hR.poincare
  let N := M.pullbackCurve (curveChange f hf (specMap R R')) hf' hεbc
  let u := t ≫ specMap R R'
  let a : SchemeHomOver u D.toBase := ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩
  have m := toR_mem c ε R' t M hR.poincare_mem
  have ma : a = h.classify u (BaseChange.toR c ε R' M) m := by
    apply h.classify_unique
    exact ⟨(BaseChange.toR_ofR_iso c ε R' (h.poincare.pullbackAlong a)).symm ≪≫
      (Scheme.Modules.pullback (BaseChange.κ c R' t).inv).mapIso hPR.some.symm⟩
  have n : FibrewiseAlgEquivZero N :=
    FibrewiseAlgEquivZero.pullbackCurve _ hf' hεbc hR.poincare_mem
  change (fstPoint c' R' D' t (hR'.classify t N n)).val =
    (postComp (pullbackHom f hf hε h h') a).val
  apply congrArg Subtype.val
  erw [fstPoint_classify c' ε' R' D' h' hR' hPR', ma, postComp_pullbackHom_classify]
  apply h'.classifyOfIso
  exact ⟨toR_pullbackCurve_iso f hf R' hf' hε hεbc M⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
