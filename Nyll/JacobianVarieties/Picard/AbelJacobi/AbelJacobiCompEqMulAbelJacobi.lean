/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityMulCompEqClassifiesRigidifyPullback
public import Nyll.JacobianVarieties.Picard.Representability.InversePairIso
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.SchemeTheory.CategoryTheory.TensorInverseIso

/-! # Compatibility of the Abel–Jacobi map with multiplication -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace AlgebraicGeometry.RelPicard

open RigidifiedLineBundle
theorem abelJacobi_comp_eq_mul_abelJacobi_of_iso_of_classify
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) c')
    (e : C ≅ C') (he : e.hom ≫ c' = c) (he' : e.inv ≫ c = c')
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')
    (aj : SchemeHomOver c D.toBase) (aj' : SchemeHomOver c' D'.toBase)
    (haj : ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) (x :
      SchemeHomOver t c),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
              (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
          (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
              ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id
                t)))).idealModule))
    (haj' : ∀ (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) (x :
      SchemeHomOver t c'),
        Nonempty ((h'.poincare.pullbackAlong
            ⟨x.val ≫ aj'.val, (Category.assoc _ _ _).trans ((congrArg
              (x.val ≫ ·) aj'.property).trans x.property)⟩).L ≅
          (RelEffCartierDiv.ofPoint c' x.val x.property).lineBundle ⊗
            (RelEffCartierDiv.ofPoint c' (t ≫ ε'.val)
              ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) ε'.property).trans (Category.comp_id
                t)))).idealModule))
    (θ : SchemeHomOver D.toBase D'.toBase)
    (hθ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle c' ε' t) (hN : FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ (Scheme.Modules.pullback (curveChange (c := c) (c' := c') e.inv he' t)).obj
          M.L ⊗
          (Scheme.Modules.pullback (pullback.snd c' t)).obj Q) →
        postComp θ (h.classify t M hM) = h'.classify t N hN)
    (K : Type u) [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)) (x :
      SchemeHomOver t c) :
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').mul t
        ⟨x.val ≫ aj.val ≫ θ.val, by rw [Category.assoc, Category.assoc, θ.property, aj.property,
          x.property]⟩
        ⟨t ≫ ε.val ≫ e.hom ≫ aj'.val, by
          rw [Category.assoc, Category.assoc, Category.assoc, aj'.property, he, ε.property,
            Category.comp_id]⟩ =
      ⟨(x.val ≫ e.hom) ≫ aj'.val, by rw [Category.assoc, Category.assoc, aj'.property, he,
        x.property]⟩ := by
  have := SmoothOfRelativeDimension.pullback_snd 1 c t
  have := SmoothOfRelativeDimension.pullback_snd 1 c' t
  let image : SchemeHomOver t c' := ⟨x.val ≫ e.hom, by rw [Category.assoc, he, x.property]⟩
  let base : SchemeHomOver t c' := ⟨(t ≫ ε.val) ≫ e.hom, by
    rw [Category.assoc, he, Category.assoc, ε.property, Category.comp_id]⟩
  have eq := RepresentsRelSubPic.mul_comp_eq_of_classifies_rigidify_pullback_of_ofPoint_of_isIso
    h h' e.inv he' θ (fun s a => h'.transformPoint h
      (fun r => repoint ε' (curveChange e.inv he' r))
      (fun r _ m => repointCut ε' _ (curveChange_snd e.inv he' r) m) θ
      (fun r M m => hθ r M m _ (repointCut ε' _ (curveChange_snd e.inv he' r) m)
        (rigCorrection ε' r ((Scheme.Modules.pullback (curveChange e.inv he' r)).obj M.L))
        ((M.isInvertible.pullback _).pullback (rigSection c' r ε')).dual.1 ⟨Iso.refl _⟩)
      a _ ((algEquivZeroCut c ε).pullback_mem _ _ a _ h.poincare_mem) ⟨Iso.refl _⟩)
    t x image base (by change (x.val ≫ e.hom) ≫ e.inv = x.val
                       rw [Category.assoc, e.hom_inv_id, Category.comp_id])
    (by change ((t ≫ ε.val) ≫ e.hom) ≫ e.inv = t ≫ ε.val
        rw [Category.assoc, e.hom_inv_id, Category.comp_id])
    (postComp aj x) (haj K t x) (postComp aj' base) (postComp aj' image)
    (haj' K t base) (haj' K t image)
  refine Eq.trans ?_ eq
  apply congrArg₂ ((RepresentsRelSubPic.relativeGroupLaw
    (P := algEquivZeroGroupCut c' ε') h').mul t)
  · exact Subtype.ext (Category.assoc _ _ _).symm
  · apply Subtype.ext
    change t ≫ ε.val ≫ e.hom ≫ aj'.val = ((t ≫ ε.val) ≫ e.hom) ≫ aj'.val
    rw [Category.assoc, Category.assoc]

end AlgebraicGeometry.RelPicard
