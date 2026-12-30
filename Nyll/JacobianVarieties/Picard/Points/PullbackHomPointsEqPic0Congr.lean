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
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.Pic0Congr
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityMulCompEqClassifiesRigidifyPullback
public import Nyll.JacobianVarieties.Picard.Rigidification.PoincareRigidifiedPullbackComposition

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityCompMulEqMulCompTransform

/-! # Pullback of points under the degree-zero Picard comparison -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicCurve
open JacobianVarieties.Picard.Proofs.PointPullback.GenPullIsoAJ

namespace AlgebraicGeometry.RelPicard

/-- Lift a point to a chosen model of the fibre. -/
theorem pointOnModel {C T S Y : Scheme.{u}} {c : C ⟶ S} {t : T ⟶ S}
    {p : Y ⟶ T} (e : Y ⟶ pullback c t) [IsIso e] (he : e ≫ pullback.snd c t = p)
    (x : SchemeHomOver t c) :
    ∃ z : SchemeHomOver (𝟙 T) p, z.val ≫ e ≫ pullback.fst c t = x.val := by
  let z := graphOver c x.val x.property
  refine ⟨⟨z ≫ inv e, ?_⟩, ?_⟩
  · rw [← he, Category.assoc, IsIso.inv_hom_id_assoc]
    exact graphOver_snd _ _ _
  · change (z ≫ inv e) ≫ e ≫ pullback.fst c t = _
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact graphOver_fst _ _ _

theorem pullbackHom_points_eq_pic0_congr_of_iso
    (R : Type u) [CommRing R]
    {C C' : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (c' : C' ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    [IsProper c'] [SmoothOfRelativeDimension 1 c'] [GeometricallyIntegral c']
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) c')
    (f : C' ≅ C) (hf : f.hom ≫ c = c') (hε : ε'.val ≫ f.hom = ε.val)
    (D : RelativePic0Designation R c) (D' : RelativePic0Designation R c')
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
    (K : Type u) [Field K] [IsAlgClosed K] (i : R →+* K)
    (F F' : Type v) [Field F] [Field F'] [Algebra K F] [Algebra K F'] [IsCurveOver K F]
      [IsCurveOver K F']
    (eF : F ≃+* F') (heF : ∀ a : K, eF (algebraMap K F a) = algebraMap K F' a)
    (M : CurveModel K F) (M' : CurveModel K F')
    (e : M.C ⟶ pullback c (Spec.map (CommRingCat.ofHom i))) [IsIso e]
    (he : e ≫ pullback.snd c (Spec.map (CommRingCat.ofHom i)) = M.toBase)
    (e' : M'.C ⟶ pullback c' (Spec.map (CommRingCat.ofHom i))) [IsIso e']
    (he' : e' ≫ pullback.snd c' (Spec.map (CommRingCat.ofHom i)) = M'.toBase)
    (hfK : ∀ (y : {q : Spec (CommRingCat.of K) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _})
        (x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
      x.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) =
        y.val ≫ e' ≫ pullback.fst c' (Spec.map (CommRingCat.ofHom i)) ≫ f.hom →
      M'.pointEquivPlace y = AlgebraicCurve.Place.congrRingEquiv eF heF (M.pointEquivPlace x))
    (pts : Pic0 K F ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom i)) D.toBase)
    (hadd : ∀ x y : Pic0 K F,
      pts (x + y) = (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul
        (Spec.map (CommRingCat.ofHom i)) (pts x) (pts y))
    (hnorm : ∀ (x s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
      s.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) =
        Spec.map (CommRingCat.ofHom i) ≫ ε.val →
      ∃ Dv : Divisor.degZero (K := K) (F := F),
        (Dv : Divisor K F) =
          Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
        (pts (Pic0.mk Dv)).val =
          x.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) ≫ aj.val)
    (pts' : Pic0 K F' ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom i)) D'.toBase)
    (hadd' : ∀ x y : Pic0 K F',
      pts' (x + y) = (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε')
        h').mul (Spec.map (CommRingCat.ofHom i)) (pts' x) (pts' y))
    (hnorm' : ∀ (x s : {q : Spec (CommRingCat.of K) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _}),
      s.val ≫ e' ≫ pullback.fst c' (Spec.map (CommRingCat.ofHom i)) =
        Spec.map (CommRingCat.ofHom i) ≫ ε'.val →
      ∃ Dv : Divisor.degZero (K := K) (F := F'),
        (Dv : Divisor K F') =
          Finsupp.single (M'.pointEquivPlace x) 1 - Finsupp.single (M'.pointEquivPlace s) 1 ∧
        (pts' (Pic0.mk Dv)).val =
          x.val ≫ e' ≫ pullback.fst c' (Spec.map (CommRingCat.ofHom i)) ≫ aj'.val) :
    ∀ z : Pic0 K F,
      (pts' (Pic0.congr eF heF z)).val =
        (pts z).val ≫ (RepresentsRelSubPic.pullbackHom f.hom hf hε h
        h').val := by
  let t := Spec.map (CommRingCat.ofHom i)
  let N := RepresentsRelSubPic.pullbackHom f.hom hf hε h h'
  let Φ {T : Scheme.{u}} (u : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c ε u) :=
    L.pullbackCurve f.hom hf hε
  have cut {T : Scheme.{u}} (u : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c ε u) :
      FibrewiseAlgEquivZero L → FibrewiseAlgEquivZero (Φ u L) :=
    FibrewiseAlgEquivZero.pullbackCurve f.hom hf hε
  have law := RepresentsRelSubPic.comp_mul_eq_mul_comp_of_transform
    (P := algEquivZeroGroupCut c' ε') (P' := algEquivZeroGroupCut c ε) h' h Φ cut
    (fun _ _ _ => ⟨Scheme.Modules.pullbackTensorObjIso _ _ _⟩)
    (fun _ => ⟨Scheme.Modules.pullbackTensorUnitObjIso _⟩) N
    (fun u => RepresentsRelSubPic.postComp_pullbackHom_classify f.hom hf hε h h' u)
  let send (z : Pic0 K F) := pts'.symm (postComp N (pts z))
  have acts (z) : pts' (send z) = postComp N (pts z) := pts'.apply_symm_apply _
  have adds (z w) : send (z + w) = send z + send w := by
    apply pts'.injective
    rw [acts, hadd, hadd', acts, acts]
    exact law.1 t (pts z) (pts w)
  let A := AddMonoidHom.mk' send adds
  let origin : SchemeHomOver t c :=
    ⟨t ≫ ε.val, by rw [Category.assoc, ε.property, Category.comp_id]⟩
  let origin' : SchemeHomOver t c' :=
    ⟨t ≫ ε'.val, by rw [Category.assoc, ε'.property, Category.comp_id]⟩
  have ω : origin'.val ≫ f.hom = origin.val := (Category.assoc _ _ _).trans (congrArg (t ≫ ·) hε)
  obtain ⟨s, hs⟩ := pointOnModel e he origin
  obtain ⟨s', hs'⟩ := pointOnModel e' he' origin'
  have relates (x : SchemeHomOver (𝟙 _) M.toBase) (x' : SchemeHomOver (𝟙 _) M'.toBase)
      (u : SchemeHomOver t c) (v : SchemeHomOver t c')
      (hx : x.val ≫ e ≫ pullback.fst c t = u.val)
      (hx' : x'.val ≫ e' ≫ pullback.fst c' t = v.val) (eq : v.val ≫ f.hom = u.val) :
      M'.pointEquivPlace x' = Place.congrRingEquiv eF heF (M.pointEquivPlace x) :=
    hfK x' x (by rw [hx, ← eq, ← hx', Category.assoc, Category.assoc])
  have : SmoothOfRelativeDimension 1 (pullback.snd c t) :=
    SmoothOfRelativeDimension.pullback_snd 1 c t
  have : SmoothOfRelativeDimension 1 (pullback.snd c' t) :=
    SmoothOfRelativeDimension.pullback_snd 1 c' t
  have diagram (u : SchemeHomOver t c) (v : SchemeHomOver t c') (eq : v.val ≫ f.hom = u.val) :
      postComp N (postComp aj u) = postComp aj' v := by
    let a := postComp aj u
    have mem := (algEquivZeroCut c ε).pullback_mem _ _ a _ h.poincare_mem
    obtain ⟨cmp⟩ := h'.transformPoint h Φ cut N
      (fun r => RepresentsRelSubPic.postComp_pullbackHom_classify f.hom hf hε h h' r)
      a _ mem ⟨Iso.refl _⟩
    obtain ⟨i₁⟩ := (pullGraph c c' t f.hom hf u.val u.property v.val v.property eq).1
    obtain ⟨i₂⟩ := (pullGraph c c' t f.hom hf origin.val origin.property origin'.val
      origin'.property ω).2
    exact h'.ext_of_iso t _ _ ⟨cmp ≪≫
      (Scheme.Modules.pullback (curveChange f.hom hf t)).mapIso (haj K t u).some ≪≫
      Scheme.Modules.pullbackTensorObjIso _ _ _ ≪≫ (i₁ ⊗ᵢ i₂) ≪≫ (haj' K t v).some.symm⟩
  intro z
  suffices eq : (Pic0.congr eF heF).toAddMonoidHom z = A z by
    exact congrArg Subtype.val ((congrArg pts' eq).trans (acts z))
  apply AddMonoidHom.eqOn_closure (s :=
    {q : Pic0 K F | ∃ (v : Place K F)
      (h : Finsupp.single v (1 : ℤ) - Finsupp.single (M.pointEquivPlace s) 1 ∈
        Divisor.degZero (K := K) (F := F)),
      q = Pic0.mk ⟨Finsupp.single v 1 - Finsupp.single (M.pointEquivPlace s) 1, h⟩}) ?_
    (Pic0.mem_closure_mk_single_sub_single IsCurveOver.forall_deg_eq_one_of_isAlgClosed
      (M.pointEquivPlace s) z)
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨x, rfl⟩ := M.pointEquivPlace.surjective v
  let u : SchemeHomOver t c := ⟨x.val ≫ e ≫ pullback.fst c t, by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e, he,
      ← Category.assoc, x.property, Category.id_comp]⟩
  let u' : SchemeHomOver t c' :=
    ⟨u.val ≫ f.inv, by rw [← hf, Category.assoc, f.inv_hom_id_assoc, u.property]⟩
  have pair : u'.val ≫ f.hom = u.val := by
    change (u.val ≫ f.inv) ≫ f.hom = _
    rw [Category.assoc, f.inv_hom_id, Category.comp_id]
  obtain ⟨x', hx'⟩ := pointOnModel e' he' u'
  obtain ⟨B, hB, eval⟩ := hnorm x s hs
  obtain ⟨B', hB', eval'⟩ := hnorm' x' s' hs'
  let E : Divisor.degZero (K := K) (F := F) := ⟨_, hv⟩
  have eB : E = B := Subtype.ext hB.symm
  have eB' : Pic0.degZeroCongr eF heF E = B' := by
    apply Subtype.ext
    rw [Pic0.coe_degZeroCongr, eB, hB, map_sub, Divisor.congr_single, Divisor.congr_single,
      ← relates x x' u u' rfl hx' pair, ← relates s s' origin origin' hs hs' ω, hB']
  have left : pts (Pic0.mk B) = postComp aj u := Subtype.ext
    (eval.trans (by simp only [postComp, u, t, Category.assoc]))
  have right : pts' (Pic0.mk B') = postComp aj' u' := by
    apply Subtype.ext
    refine eval'.trans ?_
    change _ = u'.val ≫ aj'.val
    rw [← hx', Category.assoc, Category.assoc]
  change Pic0.mk (Pic0.degZeroCongr eF heF E) = send (Pic0.mk E)
  apply pts'.injective
  rw [eB', acts, eB, left, right, diagram u u' pair]

end AlgebraicGeometry.RelPicard
