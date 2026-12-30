/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityUniqueAddMonoidHomPtsEqComp
public import Nyll.JacobianVarieties.Picard.GroupLaw.RelativeGroupLawBaseChangeEq

/-! # Compatibility of Picard points with multiplication after base change -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

/-- Use adjunction to compute addition over an extension on the original scheme. -/
theorem extendedPoints_add
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (hR : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hPR : Nonempty (hR.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    {J : Type u} [AddCommGroup J]
    (pts : J ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of R'))) (D.baseChange R').toBase)
    (hadd : ∀ a b : J, Nonempty
      ((hR.poincare.pullbackAlong (pts (a + b))).L ≅
        (hR.poincare.pullbackAlong (pts a)).L ⊗ (hR.poincare.pullbackAlong (pts b)).L))
    (a b : J) :
    let q := pts.trans (RelativeGroupLaw.baseChangePointEquiv (f := D.toBase)
      (specMap R R') (𝟙 _))
    q (a + b) = (relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul _ (q a) (q b) := by
  dsimp only
  erw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply]
  rw [hR.addAsProduct pts hadd, relativeGroupLaw_baseChange_eq R c ε D h R' hR hPR]
  exact RelativeGroupLaw.baseChangePointToBase_mul (specMap R R')
    (relativeGroupLaw (P := algEquivZeroGroupCut c ε) h) _ (pts a) (pts b)

theorem existsUnique_addMonoidHom_pts_comp_fst_eq_comp_of_mul_comp_of_baseChangeIso
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (hR : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hPR : Nonempty (hR.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    (J : Type u) [AddCommGroup J]
    (pts : J ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of R'))) (D.baseChange R').toBase)
    (hadd : ∀ a b : J, Nonempty
      ((hR.poincare.pullbackAlong (pts (a + b))).L ≅
        (hR.poincare.pullbackAlong (pts a)).L ⊗ (hR.poincare.pullbackAlong (pts b)).L))
    (ψ : SchemeHomOver D.toBase D.toBase)
    (hψmul : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D.toBase),
      NeronModelInfra.schemeHomOverComp
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s x y) ψ =
        (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s
          (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ)) :
    ∃! e : J →+ J, ∀ y : J,
      (pts (e y)).val ≫ pullback.fst D.toBase (specMap R R') =
        ((pts y).val ≫ pullback.fst D.toBase (specMap R R')) ≫ ψ.val :=
  uniqueAddAt (relativeGroupLaw (P := algEquivZeroGroupCut c ε) h)
    (pts.trans (RelativeGroupLaw.baseChangePointEquiv (f := D.toBase) (specMap R R') (𝟙 _)))
    (h.extendedPoints_add R' hR hPR pts hadd) (fun x => NeronModelInfra.schemeHomOverComp x ψ)
    (fun x y => hψmul _ x y)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
