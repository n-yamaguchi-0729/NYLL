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
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.AbelJacobiPicardRepresentability
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Pic0EquivPointsPicardRepresentability

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # Normalizing the Abel–Jacobi map in the original curve coordinates -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicCurve

namespace AlgebraicCurve.Pic0

theorem
exists_equiv_points_add_and_poincare_iso_ofPoint_of_representsRelSubPic_of_curveModel
    {k : Type u} [Field k] [IsAlgClosed k]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c] [SmoothOfRelativeDimension 1 c]
      [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)
    (D : RelativePic0Designation k c) (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase) (hgc : GeometricallyConnected D.toBase)
    (F : Type u) [Field F] [Algebra k F] [IsCurveOver k F] (_ :
      ConstantsAreBase k F)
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
  obtain ⟨a, _, fibres⟩ := exists_abelJacobi_of_representsRelSubPic k c ε D hD
  have classify := (exists_pic0_equiv_points_of_representsRelSubPic_of_abelJacobi
    k c ε D hD hsm hpr hgc a fibres).2 k (RingHom.id k) F Mdl
  rw [CommRingCat.ofHom_id, Spec.map_id] at classify
  let π := asIso (pullback.fst c (𝟙 (Spec (CommRingCat.of k))))
  let j := e ≪≫ π.symm
  have proj : j.hom ≫ pullback.fst c (𝟙 _) = e.hom :=
    (Category.assoc e.hom π.inv π.hom).trans ((congrArg (e.hom ≫ ·) π.inv_hom_id).trans
      (Category.comp_id _))
  have base : j.hom ≫ pullback.snd c (𝟙 _) = Mdl.toBase := by
    have rel : pullback.fst c (𝟙 _) ≫ c = pullback.snd c (𝟙 _) :=
      pullback.condition.trans (Category.comp_id _)
    rw [← rel, ← Category.assoc, proj, he]
  obtain ⟨points, add, normalize⟩ := classify j.hom base
  let back (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) :
      SchemeHomOver (𝟙 _) Mdl.toBase :=
    ⟨x.val ≫ e.inv, by rw [← he, Category.assoc, e.inv_hom_id_assoc]; exact x.property⟩
  have recover (x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) :
      (back x).val ≫ j.hom ≫ pullback.fst c (𝟙 _) = x.val := by
    rw [proj]
    exact (Category.assoc x.val e.inv e.hom).trans
      ((congrArg (x.val ≫ ·) e.inv_hom_id).trans (Category.comp_id _))
  refine ⟨points, add, ?_⟩
  intro P Z description
  obtain ⟨W, div, value⟩ := normalize (back P) (back ε)
    ((recover ε).trans (Category.id_comp ε.val).symm)
  have same : Z = W := Subtype.ext (description.trans div.symm)
  let image : SchemeHomOver (𝟙 _) D.toBase :=
    ⟨P.val ≫ a.val, by rw [Category.assoc, a.property, P.property]⟩
  have identified : points (Pic0.mk W) = image := by
    refine Subtype.ext (value.trans ?_)
    change (back P).val ≫ j.hom ≫ pullback.fst c (𝟙 _) ≫ a.val = P.val ≫ a.val
    rw [← Category.assoc j.hom, ← Category.assoc (back P).val, recover]
  rw [same, identified]
  have canonical := fibres k (𝟙 _) P
  have eq : (⟨𝟙 _ ≫ ε.val, by rw [Category.id_comp]; exact ε.property⟩ :
      SchemeHomOver (𝟙 _) c) = ε := Subtype.ext (Category.id_comp _)
  have transport := congrArg (fun q : SchemeHomOver (𝟙 _) c =>
    (RelEffCartierDiv.ofPoint c q.val q.property).idealModule) eq
  erw [transport] at canonical
  exact canonical

end AlgebraicCurve.Pic0
