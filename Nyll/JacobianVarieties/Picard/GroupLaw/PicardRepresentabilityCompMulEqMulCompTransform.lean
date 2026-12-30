/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.UniqueHom
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityPullbackMulIso

/-! # Multiplication on represented Picard points via tensor products -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace JacobianVarieties.Picard.Proofs.TMul.AlgebraicGeometry.RelPicard.RepresentsRelSubPic

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicGroupCondition c ε} {P' : SubPicGroupCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    (h' : RepresentsRelSubPic c' ε' P'.toSubPicCondition D')
    (Φ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c' ε' t → RigidifiedLineBundle c ε t)
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t),
      P'.P t M → P.P t (Φ t M))
    (φ : SchemeHomOver D'.toBase D.toBase)
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
        (hM : P'.P t M),
        postComp φ (h'.classify t M hM) = h.classify t (Φ t M) (hcut t M hM))

include hφ in
theorem mk_pullbackAlong_postComp_of_transform {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R))
    (x : SchemeHomOver s D'.toBase) :
    (Quotient.mk _ (h.poincare.pullbackAlong (postComp φ x)) : RigidifiedLineBundle.Classes c ε s) =
      Quotient.mk _ (Φ s (h'.poincare.pullbackAlong x)) :=
  Quotient.sound (h.transformPoint h' Φ hcut φ hφ x _
    (P'.toSubPicCondition.pullback_mem _ _ x _ h'.poincare_mem) ⟨Iso.refl _⟩)

include hφ in
theorem mk_transform_eq_of_nonempty_iso {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c' ε' s) (hM : P'.P s M) (hM' : P'.P s M')
    (e : Nonempty (M.L ≅ M'.L)) :
    (Quotient.mk _ (Φ s M) : RigidifiedLineBundle.Classes c ε s) = Quotient.mk _ (Φ s M') := by
  let x := h'.classify s M hM
  obtain ⟨i⟩ := h'.classify_spec s M hM
  obtain ⟨j⟩ := e
  obtain ⟨l⟩ := h.transformPoint h' Φ hcut φ hφ x M hM ⟨i⟩
  obtain ⟨r⟩ := h.transformPoint h' Φ hcut φ hφ x M' hM' ⟨i ≪≫ j⟩
  exact Quotient.sound ⟨l.symm ≪≫ r⟩

include hφ in
theorem schemeHomOverComp_mul_of_transform
    (htensor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (M M' : RigidifiedLineBundle c' ε' t),
      Nonempty ((Φ t (M.tensor M')).L ≅ ((Φ t M).tensor (Φ t M')).L))
    {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D'.toBase) :
    NeronModelInfra.schemeHomOverComp (h'.relativeGroupLaw.mul s x y) φ =
      h.relativeGroupLaw.mul s (NeronModelInfra.schemeHomOverComp x φ)
        (NeronModelInfra.schemeHomOverComp y φ) := by
  have mem (z : SchemeHomOver s D'.toBase) :=
    P'.toSubPicCondition.pullback_mem _ _ z _ h'.poincare_mem
  have point (z : SchemeHomOver s D'.toBase) :=
    h.transformPoint h' Φ hcut φ hφ z _ (mem z) ⟨Iso.refl _⟩
  obtain ⟨e⟩ := h.transformPoint h' Φ hcut φ hφ (h'.relativeGroupLaw.mul s x y) _
    (P'.tensor_mem _ _ _ (mem x) (mem y)) (h'.nonempty_pullbackAlong_mul_iso s x y)
  obtain ⟨prod⟩ := h.nonempty_pullbackAlong_mul_iso s (postComp φ x) (postComp φ y)
  apply h.ext_of_iso
  exact ⟨e ≪≫ (htensor s (h'.poincare.pullbackAlong x) (h'.poincare.pullbackAlong y)).some
    ≪≫ ((point x).some.symm ⊗ᵢ (point y).some.symm)
    ≪≫ prod.symm⟩

include hφ in
theorem zeroSection_comp_of_transform
    (hunit : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      Nonempty ((Φ t (RigidifiedLineBundle.unit t)).L ≅
        (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L)) :
    D'.zeroSection ≫ φ.val = D.zeroSection := by
  let x : SchemeHomOver (𝟙 _) D'.toBase := ⟨D'.zeroSection, D'.zeroSection_toBase⟩
  let y : SchemeHomOver (𝟙 _) D.toBase := ⟨D.zeroSection, D.zeroSection_toBase⟩
  obtain ⟨i⟩ := h.transformPoint h' Φ hcut φ hφ x _ (P'.toSubPicCondition.unit_mem _) h'.zero
  exact congrArg Subtype.val (h.ext_of_iso _ (postComp φ x) y
    ⟨i ≪≫ (hunit _).some ≪≫ h.zero.some.symm⟩)

end JacobianVarieties.Picard.Proofs.TMul.AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.TMul.AlgebraicGeometry.RelPicard.RepresentsRelSubPic in
theorem _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.comp_mul_eq_mul_comp_of_transform
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicGroupCondition c ε} {P' : SubPicGroupCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    (h' : RepresentsRelSubPic c' ε' P'.toSubPicCondition D')
    (Φ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c' ε' t → RigidifiedLineBundle c ε t)
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t),
      P'.P t M → P.P t (Φ t M))
    (htensor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (M M' : RigidifiedLineBundle c' ε' t),
      Nonempty ((Φ t (M.tensor M')).L ≅ ((Φ t M).tensor (Φ t M')).L))
    (hunit : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      Nonempty ((Φ t (RigidifiedLineBundle.unit t)).L ≅
        (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L))
    (φ : SchemeHomOver D'.toBase D.toBase)
    (hφ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
        (hM : P'.P t M),
        postComp φ (h'.classify t M hM) = h.classify t (Φ t M) (hcut t M hM)) :
    (∀ {T : Scheme.{u}} (s : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D'.toBase),
      NeronModelInfra.schemeHomOverComp (h'.relativeGroupLaw.mul s x y) φ =
        h.relativeGroupLaw.mul s (NeronModelInfra.schemeHomOverComp x φ)
          (NeronModelInfra.schemeHomOverComp y φ)) ∧
    D'.zeroSection ≫ φ.val = D.zeroSection := by
  constructor
  · exact fun s => schemeHomOverComp_mul_of_transform h h' Φ hcut φ hφ htensor s
  · exact zeroSection_comp_of_transform h h' Φ hcut φ hφ hunit
