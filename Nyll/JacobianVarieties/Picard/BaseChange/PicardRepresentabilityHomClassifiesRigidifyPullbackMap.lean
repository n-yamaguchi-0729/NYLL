/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityHomClassifiesRigidifyPullbackCurveChange
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPullbackMulIso
public import Nyll.JacobianVarieties.Picard.Representability.PullbackOneIso
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.PicardRepresentabilityPoincarePullbackMulIso

/-! # Classifying inverse image over a split endomorphism of the base -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

noncomputable section

open RigidifiedLineBundle

namespace JacobianVarieties.Picard.Proofs.PullbackMapExistence.P2mSemilin

export AlgebraicGeometry.RelPicard.NormChange (nonempty_pullback_fst_ofInvertible_iso)

section Transform

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  (β β' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)) (hβ : β' ≫ β = 𝟙 (Spec (CommRingCat.of
    R)))
  (f : C ⟶ C) (hf : f ≫ c = c ≫ β)

/-- The map on pullbacks induced by the curve map and the change of base. -/
def fT {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) : pullback c (t ≫ β') ⟶ pullback c t :=
  pullback.map _ _ _ _ f (𝟙 T) β hf.symm
    ((Category.assoc t β' β).trans ((congrArg (t ≫ ·) hβ).trans
      ((Category.comp_id t).trans (Category.id_comp t).symm)))

theorem fT_snd {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    fT β β' hβ f hf t ≫ pullback.snd c t = pullback.snd c (t ≫ β') :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- Postcompose the structure maps of both schemes with `β'`. -/
def shift {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) : SchemeHomOver (t' ≫ β') (t ≫ β') :=
  overHomToSchemeHomOver ((Over.map β').map (schemeHomOverToOverHom ψ))

theorem fT_baseChangeSnd {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) :
    fT β β' hβ f hf t' ≫ baseChangeSnd c ψ = baseChangeSnd c (shift β' ψ) ≫ fT β β' hβ f hf t := by
  unfold fT baseChangeSnd
  rw [pullback.map_comp, pullback.map_comp]
  apply pullback.hom_ext <;>
    simp only [pullback.map, pullback.lift_fst, pullback.lift_snd,
      Category.id_comp, Category.comp_id]; rfl

theorem hinv {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    Scheme.Modules.IsInvertible ((Scheme.Modules.pullback (fT β β' hβ f hf t)).obj M.L) :=
  M.isInvertible.pullback (fT β β' hβ f hf t)

/-- Pull back and rigidify the bundle over the shifted base map. -/
def Psi {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    RigidifiedLineBundle c ε (t ≫ β') :=
  repoint ε (fT β β' hβ f hf t) M

theorem hcut {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (Psi (ε := ε) β β' hβ f hf t M) :=
  repointCut ε _ (fT_snd β β' hβ f hf t) hM

end Transform

section Law

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {D : RelativePic0Designation R c}
  (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)

theorem nonempty_poincare_pullbackAlong_law_mul_iso {T : Scheme.{u}}
    (s : T ⟶ Spec (CommRingCat.of R))
    (x y : SchemeHomOver s D.toBase) :
    Nonempty ((h.poincare.pullbackAlong
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s x y)).L ≅
      ((h.poincare.pullbackAlong x).tensor (h.poincare.pullbackAlong y)).L) :=
  RepresentsRelSubPic.nonempty_pullbackAlong_mul_iso (P := algEquivZeroGroupCut c ε) h s x y

theorem nonempty_poincare_pullbackAlong_law_one_iso {T : Scheme.{u}}
    (s : T ⟶ Spec (CommRingCat.of R)) :
    Nonempty ((h.poincare.pullbackAlong
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one s)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) s).L) :=
  RepresentsRelSubPic.nonempty_pullbackAlong_one_iso (P := algEquivZeroGroupCut c ε) h s

end Law

section Clauses

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c} {D : RelativePic0Designation R c}
  (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (β β' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R)) (hβ : β' ≫ β = 𝟙 (Spec (CommRingCat.of
    R)))
  (f : C ⟶ C) (hf : f ≫ c = c ≫ β)
  (N : SchemeHomOver (D.toBase ≫ β') D.toBase)
  (hN : Nonempty ((h.poincare.pullbackAlong N).L ≅ (Psi (ε := ε) β β' hβ f hf D.toBase
    h.poincare).L))

/-- Compose the shifted point with the map of representing schemes. -/
def tw {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (z : SchemeHomOver t D.toBase) :
    SchemeHomOver (t ≫ β') D.toBase :=
  postComp N (shift β' z)

include hN in
theorem keyA {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase) :
    Nonempty ((h.poincare.pullbackAlong (tw β' N a)).L ≅ (Psi (ε := ε) β β' hβ f hf t
      (h.poincare.pullbackAlong a)).L) := by
  obtain ⟨i⟩ := pullbackAlong_congr (shift β' a) hN
  obtain ⟨j⟩ := repointAlong ε _ a (shift β' a) _ (fT_baseChangeSnd β β' hβ f hf a) h.poincare
  exact ⟨(h.poincare.pullbackAlongPullbackAlongIso N (shift β' a)).symm ≪≫ i ≪≫ j⟩

include hN in
theorem keyB {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t D.toBase) :
    tw β' N ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t x y) =
      (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul (t ≫ β') (tw β'
        N x) (tw β' N y) := by
  apply h.ext_of_iso (t ≫ β')
  let z := (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t x y
  let p := fT β β' hβ f hf t
  obtain ⟨i⟩ := nonempty_poincare_pullbackAlong_law_mul_iso h t x y
  obtain ⟨j⟩ := nonempty_poincare_pullbackAlong_law_mul_iso h _ (tw β' N x) (tw β' N y)
  obtain ⟨prod⟩ := repointTensor ε p (h.poincare.pullbackAlong x) (h.poincare.pullbackAlong y)
  have point := keyA h β β' hβ f hf N hN t
  refine ⟨(point z).some ≪≫ ?_ ≪≫ prod ≪≫
    ((point x).some.symm ⊗ᵢ (point y).some.symm) ≪≫ j.symm⟩
  exact repointIso ε p (M := h.poincare.pullbackAlong z)
    (N := (h.poincare.pullbackAlong x).tensor (h.poincare.pullbackAlong y)) i

include hN in
theorem keyC {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    tw β' N ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one t) =
      (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one (t ≫ β') := by
  apply h.ext_of_iso (t ≫ β')
  let z := (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one t
  let p := fT β β' hβ f hf t
  obtain ⟨i⟩ := nonempty_poincare_pullbackAlong_law_one_iso h t
  obtain ⟨j⟩ := nonempty_poincare_pullbackAlong_law_one_iso h (t ≫ β')
  obtain ⟨unitIso⟩ := repointUnit ε p (ε := ε)
  exact ⟨(keyA h β β' hβ f hf N hN t z).some ≪≫
    repointIso ε p (M := h.poincare.pullbackAlong z)
      (N := RigidifiedLineBundle.unit (c := c) (ε := ε) t) i ≪≫ unitIso ≪≫ j.symm⟩

end Clauses

end JacobianVarieties.Picard.Proofs.PullbackMapExistence.P2mSemilin

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.PullbackMapExistence.P2mSemilin

theorem exists_hom_classifies_rigidify_pullback_map_of_comp_eq_comp
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (β β' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of R))
    (hβ : β' ≫ β = 𝟙 (Spec (CommRingCat.of R)))
    (f : C ⟶ C) (hf : f ≫ c = c ≫ β) :
    ∃ N : SchemeHomOver (D.toBase ≫ β') D.toBase,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
        Nonempty ((h.poincare.pullbackAlong
            (⟨a.val ≫ N.val, by rw [Category.assoc, N.property, ← Category.assoc, a.property]⟩ :
              SchemeHomOver (t ≫ β') D.toBase)).L ≅
          Scheme.Modules.rigidify (rigSection c (t ≫ β') ε) (pullback.snd c (t ≫ β'))
            ((Scheme.Modules.pullback
                (pullback.map c (t ≫ β') c t f (𝟙 T) β hf.symm
                  (by rw [Category.assoc, hβ, Category.comp_id, Category.id_comp]))).obj
              (h.poincare.pullbackAlong a).L))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t D.toBase),
        (⟨((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul t x y).val ≫
          N.val,
            by
              rw [Category.assoc, N.property, ← Category.assoc,
                ((RepresentsRelSubPic.relativeGroupLaw
                  (P := algEquivZeroGroupCut c ε) h).mul t x y).property]⟩ :
            SchemeHomOver (t ≫ β') D.toBase) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul (t ≫ β')
            ⟨x.val ≫ N.val, by rw [Category.assoc, N.property, ← Category.assoc, x.property]⟩
            ⟨y.val ≫ N.val, by rw [Category.assoc, N.property, ← Category.assoc, y.property]⟩) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
        ((RepresentsRelSubPic.relativeGroupLaw
          (P := algEquivZeroGroupCut c ε) h).one t).val ≫ N.val =
          ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one (t ≫
            β')).val) := by
  have mem := hcut β β' hβ f hf D.toBase h.poincare h.poincare_mem
  have witness := h.classify_spec (D.toBase ≫ β')
    (Psi β β' hβ f hf D.toBase h.poincare) mem
  exact ⟨_, fun t a => keyA h β β' hβ f hf _ witness t a,
    fun t => keyB h β β' hβ f hf _ witness t,
    fun t => congrArg Subtype.val (keyC h β β' hβ f hf _ witness t)⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
