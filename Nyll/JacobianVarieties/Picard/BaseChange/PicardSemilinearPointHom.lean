/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityUniqueAddMonoidHomPtsCompFstEqCompMulComp

/-! # Semilinear homomorphisms on Picard points -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

theorem existsUnique_addMonoidHom_pts_comp_fst_eq_comp_of_semilinear_mul_comp_of_baseChangeIso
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
    (σ : R →+* R) (hσ : (algebraMap R R').comp σ = algebraMap R R')
    (χ : SchemeHomOver (D.toBase ≫ Spec.map (CommRingCat.ofHom σ)) D.toBase)
    (hχmul : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D.toBase),
      ((RepresentsRelSubPic.relativeGroupLaw
        (P := algEquivZeroGroupCut c ε) h).mul s x y).val ≫ χ.val =
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul
          (s ≫ Spec.map (CommRingCat.ofHom σ))
          ⟨x.val ≫ χ.val, by rw [Category.assoc, χ.property, ← Category.assoc, x.property]⟩
          ⟨y.val ≫ χ.val, by rw [Category.assoc, χ.property, ← Category.assoc, y.property]⟩).val) :
    ∃! e : J →+ J, ∀ y : J,
      (pts (e y)).val ≫ pullback.fst D.toBase (specMap R R') =
        ((pts y).val ≫ pullback.fst D.toBase (specMap R R')) ≫ χ.val := by
  let s := 𝟙 (Spec (.of R')) ≫ specMap R R'
  let G := relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
  have fixed : s ≫ Spec.map (CommRingCat.ofHom σ) = s := by
    unfold s specMap Scheme.TwoAffineOpenCover.specMap
    rw [Category.assoc, ← Spec.map_comp]
    exact congrArg (fun r : R →+* R' => 𝟙 _ ≫ Spec.map (CommRingCat.ofHom r)) hσ
  let act (x : SchemeHomOver s D.toBase) : SchemeHomOver s D.toBase :=
    ⟨x.val ≫ χ.val, by rw [Category.assoc, χ.property, ← Category.assoc, x.property, fixed]⟩
  refine uniqueAddAt G
    (pts.trans (RelativeGroupLaw.baseChangePointEquiv (f := D.toBase) (specMap R R') (𝟙 _)))
    (h.extendedPoints_add R' hR hPR pts hadd) act ?_
  intro x y
  apply Subtype.ext
  exact (hχmul s x y).trans (G.mul_val_congr (x' := act x) (y' := act y) rfl rfl)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
