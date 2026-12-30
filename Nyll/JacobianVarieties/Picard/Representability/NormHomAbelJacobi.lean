/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityMulCompEqClassifiesRigidifyNorm
public import Nyll.JacobianVarieties.Picard.BaseChange.IsPullbackBaseChangeSndCurveChange

/-! # The norm homomorphism on the Abel–Jacobi image -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.NormChange

noncomputable section

namespace JacobianVarieties.Picard.Proofs.NormAbelJacobi.P2mNormHom

open JacobianVarieties.Picard.Proofs.NormMultiplication.P2mNormHomCrux
  (hinv Phi hcongr hcut hunit htensor)

section

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
  (π : C' ⟶ C) (hπ : π ≫ c = c')
  [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
  (d : ℕ) (hd : ∀ y : C, π.finrank y = d)

include hd

theorem hnat {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c' ε' t) :
    Nonempty (((Phi (ε := ε) π hπ d hd t M).pullbackAlong ψ).L ≅
      (Phi (ε := ε) π hπ d hd t' (M.pullbackAlong ψ)).L) := by
  obtain ⟨comp⟩ := (degreeOnTest π hπ d hd t).specialize
    (isPullback_baseChangeSnd_curveChange π hπ ψ) M.isInvertible (Iso.refl _)
  exact ⟨(RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) ψ
    (hinv π hπ d hd t M)).some ≪≫
    Scheme.Modules.rigidifyMapIso (rigSection c t' ε) (pullback.snd c t') comp⟩

end

variable {K : Type u} [Field K]

local notation "SK" => Spec (CommRingCat.of K)

theorem normHom_abelJacobi
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : {q : Spec (CommRingCat.of K) ⟶ C // q ≫ c = 𝟙 _})
    (D : RelativePic0Designation K c)
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (aj : SchemeHomOver c D.toBase)
    (haj : ∀ x : {q : Spec (CommRingCat.of K) ⟶ C // q ≫ c = 𝟙 _},
      Nonempty ((h.poincare.pullbackAlong
          ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (𝟙 (Spec (CommRingCat.of K)) ≫ ε.val)
            ((Category.assoc _ _ _).trans ((congrArg (𝟙 (Spec
              (CommRingCat.of K)) ≫ ·) ε.property).trans
              (Category.comp_id _)))).idealModule))
    {C' : Scheme.{u}} (c' : C' ⟶ Spec (CommRingCat.of K)) [IsProper c'] [SmoothOfRelativeDimension
      1 c']
    (ε' : {q : Spec (CommRingCat.of K) ⟶ C' // q ≫ c' = 𝟙 _})
    (D' : RelativePic0Designation K c')
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')
    (aj' : SchemeHomOver c' D'.toBase)
    (haj' : ∀ x : {q : Spec (CommRingCat.of K) ⟶ C' // q ≫ c' = 𝟙 _},
      Nonempty ((h'.poincare.pullbackAlong
          ⟨x.val ≫ aj'.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) aj'.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c' x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c' (𝟙 (Spec (CommRingCat.of K)) ≫ ε'.val)
            ((Category.assoc _ _ _).trans ((congrArg (𝟙 (Spec
              (CommRingCat.of K)) ≫ ·) ε'.property).trans
              (Category.comp_id _)))).idealModule))
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ x : C, π.finrank x = d)
    (N : SchemeHomOver D'.toBase D.toBase)
    (hN : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (M : RigidifiedLineBundle c' ε' t)
        (hM : (algEquivZeroCut c' ε').P t M),
        postComp N (h'.classify t M hM) =
          h.classify t (Phi (ε := ε) π hπ d hd t M) (hcut (ε := ε) π hπ d hd t M hM))
    (y : {q : Spec (CommRingCat.of K) ⟶ C' // q ≫ c' = 𝟙 _}) :
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul (𝟙 _)
        ⟨(y.val ≫ aj'.val) ≫ N.val,
          (Category.assoc _ _ _).trans ((congrArg ((y.val ≫ aj'.val) ≫ ·) N.property).trans
            ((Category.assoc _ _ _).trans ((congrArg (y.val ≫ ·) aj'.property).trans y.property)))⟩
        ⟨(ε'.val ≫ π) ≫ aj.val,
          (Category.assoc _ _ _).trans ((congrArg ((ε'.val ≫ π) ≫ ·) aj.property).trans
            ((Category.assoc _ _ _).trans ((congrArg (ε'.val ≫ ·) hπ).trans ε'.property)))⟩ =
      ⟨(y.val ≫ π) ≫ aj.val,
        (Category.assoc _ _ _).trans ((congrArg ((y.val ≫ π) ≫ ·) aj.property).trans
          ((Category.assoc _ _ _).trans ((congrArg (y.val ≫ ·) hπ).trans y.property)))⟩ := by
  have := SmoothOfRelativeDimension.pullback_snd 1 c (𝟙 SK)
  have := SmoothOfRelativeDimension.pullback_snd 1 c' (𝟙 SK)
  let push (z : SchemeHomOver (𝟙 SK) c') : SchemeHomOver (𝟙 SK) c :=
    ⟨z.val ≫ π, by rw [Category.assoc, hπ, z.property]⟩
  refine RepresentsRelSubPic.mul_comp_eq_of_classifies_rigidify_normModule_of_ofPoint
    h h' π hπ d hd N ?_ (𝟙 SK) y (push ε') (push y) ?_ rfl (postComp aj' y) (haj' y)
    (postComp aj (push ε')) (postComp aj (push y)) (haj (push ε')) (haj (push y))
  · intro T t x
    exact h.transformPoint h' (Phi (ε := ε) π hπ d hd) (hcut (ε := ε) π hπ d hd)
      N hN x _ ((algEquivZeroCut c' ε').pullback_mem _ _ x _ h'.poincare_mem) ⟨Iso.refl _⟩
  · exact congrArg (· ≫ π) (Category.id_comp ε'.val).symm

end JacobianVarieties.Picard.Proofs.NormAbelJacobi.P2mNormHom

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormMultiplication.P2mNormHomCrux
  (Phi hcongr hcut hunit htensor) in
open JacobianVarieties.Picard.Proofs.NormAbelJacobi.P2mNormHom in
theorem exists_normHom_abelJacobi
    {K : Type u} [Field K]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K)) [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : {q : Spec (CommRingCat.of K) ⟶ C // q ≫ c = 𝟙 _})
    (D : RelativePic0Designation K c)
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (aj : SchemeHomOver c D.toBase)
    (haj : ∀ x : {q : Spec (CommRingCat.of K) ⟶ C // q ≫ c = 𝟙 _},
      Nonempty ((h.poincare.pullbackAlong
          ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c (𝟙 (Spec (CommRingCat.of K)) ≫ ε.val)
            ((Category.assoc _ _ _).trans ((congrArg (𝟙 (Spec
              (CommRingCat.of K)) ≫ ·) ε.property).trans
              (Category.comp_id _)))).idealModule))
    {C' : Scheme.{u}} (c' : C' ⟶ Spec (CommRingCat.of K)) [IsProper c'] [SmoothOfRelativeDimension
      1 c']
    (ε' : {q : Spec (CommRingCat.of K) ⟶ C' // q ≫ c' = 𝟙 _})
    (D' : RelativePic0Designation K c')
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')
    (aj' : SchemeHomOver c' D'.toBase)
    (haj' : ∀ x : {q : Spec (CommRingCat.of K) ⟶ C' // q ≫ c' = 𝟙 _},
      Nonempty ((h'.poincare.pullbackAlong
          ⟨x.val ≫ aj'.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) aj'.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint c' x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint c' (𝟙 (Spec (CommRingCat.of K)) ≫ ε'.val)
            ((Category.assoc _ _ _).trans ((congrArg (𝟙 (Spec
              (CommRingCat.of K)) ≫ ·) ε'.property).trans
              (Category.comp_id _)))).idealModule))
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ x : C, π.finrank x = d) :
    ∃ N : SchemeHomOver D'.toBase D.toBase,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t D'.toBase),
        NeronModelInfra.schemeHomOverComp
            ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').mul t x y)
              N =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t
            (NeronModelInfra.schemeHomOverComp x N) (NeronModelInfra.schemeHomOverComp y N)) ∧
      D'.zeroSection ≫ N.val = D.zeroSection ∧
      ∀ y : {q : Spec (CommRingCat.of K) ⟶ C' // q ≫ c' = 𝟙 _},
        (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul (𝟙 _)
            ⟨(y.val ≫ aj'.val) ≫ N.val,
              (Category.assoc _ _ _).trans ((congrArg ((y.val ≫ aj'.val) ≫ ·) N.property).trans
                ((Category.assoc _ _ _).trans ((congrArg
                  (y.val ≫ ·) aj'.property).trans y.property)))⟩
            ⟨(ε'.val ≫ π) ≫ aj.val,
              (Category.assoc _ _ _).trans ((congrArg ((ε'.val ≫ π) ≫ ·) aj.property).trans
                ((Category.assoc _ _ _).trans ((congrArg (ε'.val ≫ ·) hπ).trans ε'.property)))⟩ =
          ⟨(y.val ≫ π) ≫ aj.val,
            (Category.assoc _ _ _).trans ((congrArg ((y.val ≫ π) ≫ ·) aj.property).trans
              ((Category.assoc _ _ _).trans ((congrArg (y.val ≫ ·) hπ).trans y.property)))⟩ := by
  obtain ⟨N, law, _⟩ := existsUnique_hom_of_transform h h' (Phi (ε := ε) π hπ d hd)
    (hcongr (ε := ε) π hπ d hd) (hnat (ε := ε) π hπ d hd) (hcut (ε := ε) π hπ d hd)
  refine ⟨N, ?_⟩
  have compat := comp_mul_eq_mul_comp_of_transform (P := algEquivZeroGroupCut c ε)
    (P' := algEquivZeroGroupCut c' ε') h h' (Phi (ε := ε) π hπ d hd) (hcut (ε := ε) π hπ d hd)
    (htensor (ε := ε) π hπ d hd) (hunit (ε := ε) (ε' := ε') π hπ d hd) N law
  exact ⟨compat.1, compat.2, normHom_abelJacobi c ε D h aj haj c' ε' D' h' aj' haj' π hπ d hd N law⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-instance] PresheafOfModules.ExteriorPower.instModulePresheafAb

attribute [-simp]
  AlgebraicGeometry.Scheme.Modules.exteriorPower_obj
  AlgebraicGeometry.Scheme.Modules.normModuleFunctor_obj
  PresheafOfModules.ExteriorPower.appₗ_apply
  PresheafOfModules.exteriorPower_map_ιMulti
