/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPullbackMulIso
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase

/-! # Uniqueness of the induced map on Picard points -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

/-- Transport a multiplicative operation on test points to an additive endomorphism. -/
theorem uniqueAddAt {R : Type u} [CommRing R] {A T : Scheme.{u}}
    {f : A ⟶ Spec (.of R)} {t : T ⟶ Spec (.of R)} {J : Type v} [AddCommGroup J]
    (G : RelativeGroupLaw R f) (pts : J ≃ SchemeHomOver t f)
    (sum : ∀ a b, pts (a + b) = G.mul t (pts a) (pts b))
    (act : SchemeHomOver t f → SchemeHomOver t f)
    (law : ∀ x y, act (G.mul t x y) = G.mul t (act x) (act y)) :
    ∃! e : J →+ J, ∀ a, (pts (e a)).val = (act (pts a)).val := by
  let go := pts.symm ∘ act ∘ pts
  have eq (a : J) : pts (go a) = act (pts a) := pts.apply_symm_apply _
  have hom (a b : J) : go (a + b) = go a + go b := by
    apply pts.injective
    rw [eq, sum, law, sum, eq, eq]
  refine ⟨AddMonoidHom.mk' go hom, fun a => congrArg Subtype.val (eq a), ?_⟩
  intro e he
  apply AddMonoidHom.ext
  intro a
  apply pts.injective
  exact (Subtype.ext (he a)).trans (eq a).symm

theorem addAsProduct
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {J : Type u} [AddCommGroup J]
    (pts : J ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) D.toBase)
    (hadd : ∀ a b : J, Nonempty
      ((h.poincare.pullbackAlong (pts (a + b))).L ≅
        (h.poincare.pullbackAlong (pts a)).L ⊗ (h.poincare.pullbackAlong (pts b)).L))
    (a b : J) : pts (a + b) =
      (relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul _ (pts a) (pts b) := by
  apply h.ext_of_iso
  exact ⟨(hadd a b).some ≪≫ (h.nonempty_pullbackAlong_mul_iso
    (P := algEquivZeroGroupCut c ε) _ (pts a) (pts b)).some.symm⟩

theorem existsUnique_addMonoidHom_pts_eq_comp_of_mul_comp
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (J : Type u) [AddCommGroup J]
    (pts : J ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) D.toBase)
    (hadd : ∀ a b : J, Nonempty
      ((h.poincare.pullbackAlong (pts (a + b))).L ≅
        (h.poincare.pullbackAlong (pts a)).L ⊗ (h.poincare.pullbackAlong (pts b)).L))
    (ψ : SchemeHomOver D.toBase D.toBase)
    (hψmul : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D.toBase),
      NeronModelInfra.schemeHomOverComp
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s x y) ψ =
        (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s
          (NeronModelInfra.schemeHomOverComp x ψ) (NeronModelInfra.schemeHomOverComp y ψ)) :
    ∃! e : J →+ J, ∀ y : J, (pts (e y)).val = (pts y).val ≫ ψ.val :=
  uniqueAddAt (relativeGroupLaw (P := algEquivZeroGroupCut c ε) h) pts
    (h.addAsProduct pts hadd) (fun x => NeronModelInfra.schemeHomOverComp x ψ)
    (fun x y => hψmul _ x y)

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
