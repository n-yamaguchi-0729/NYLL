/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

/-! # Classifying transformed families via the represented presheaf -/

@[expose] public section

universe u

open CategoryTheory NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicCondition c ε} {P' : SubPicCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P D) (h' : RepresentsRelSubPic c' ε' P' D')
    (Φ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c' ε' t → RigidifiedLineBundle c ε t)
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t),
      P'.P t M → P.P t (Φ t M))

/-- Compute the image of any point from any chosen family representing it. -/
theorem transformPoint (g : SchemeHomOver D'.toBase D.toBase)
    (law : ∀ {T : Scheme.{u}} (s : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c' ε' s)
      (m : P'.P s L), postComp g (h'.classify s L m) = h.classify s (Φ s L) (hcut s L m))
    {T : Scheme.{u}} {s : T ⟶ Spec (.of R)} (x : SchemeHomOver s D'.toBase)
    (L : RigidifiedLineBundle c' ε' s) (m : P'.P s L)
    (e : Nonempty ((h'.poincare.pullbackAlong x).L ≅ L.L)) :
    Nonempty ((h.poincare.pullbackAlong (postComp g x)).L ≅ (Φ s L).L) := by
  rw [h'.classify_unique s L m x e, law]
  exact h.classify_spec s _ _

/-- Classifying maps depend only on the isomorphism class of the source. -/
theorem classifyOfIso {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
    (M M' : RigidifiedLineBundle c ε t) (hM : P.P t M) (hM' : P.P t M')
    (i : Nonempty (M.L ≅ M'.L)) : h.classify t M hM = h.classify t M' hM' := by
  let q : RigidifiedLineBundle.Classes c ε t := Quotient.mk _ M'
  have e : Quotient.mk _ (h.poincare.pullbackAlong (h.classify t M hM)) = q := by
    exact (Quotient.sound (h.classify_spec t M hM)).trans (Quotient.sound i)
  exact (h.eq_classifyClass t q hM' _ e).trans
    (h.eq_classifyClass t q hM' _ (Quotient.sound (h.classify_spec t M' hM'))).symm

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

namespace JacobianVarieties.Picard.Proofs.Transform.AlgebraicGeometry.RelPicard.RepresentsRelSubPic

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicCondition c ε} {P' : SubPicCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P D) (h' : RepresentsRelSubPic c' ε' P' D')
    (Φ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c' ε' t → RigidifiedLineBundle c ε t)
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t),
      P'.P t M → P.P t (Φ t M))

/-- Evaluate the transformed class at the universal family. -/
noncomputable def transformHom : SchemeHomOver D'.toBase D.toBase :=
  h.classifyClass D'.toBase (Quotient.mk _ (Φ D'.toBase h'.poincare)) (hcut _ _ h'.poincare_mem)

variable
    (hcongr : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (M M' : RigidifiedLineBundle c' ε' t),
      Nonempty (M.L ≅ M'.L) → Nonempty ((Φ t M).L ≅ (Φ t M').L))
    (hnat : ∀ {T T' : Scheme.{u}}
      {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c' ε' t),
      Nonempty (((Φ t M).pullbackAlong ψ).L ≅ (Φ t' (M.pullbackAlong ψ)).L))

include hcongr hnat in
theorem postComp_transformHom_classify {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M : RigidifiedLineBundle c' ε' t) (hM : P'.P t M) :
    postComp (transformHom h h' Φ hcut) (h'.classify t M hM) =
      h.classify t (Φ t M) (hcut t M hM) := by
  let x := h'.classify t M hM
  let g := transformHom h h' Φ hcut
  have universal : (Quotient.mk _ (h.poincare.pullbackAlong g) :
      RigidifiedLineBundle.Classes c ε D'.toBase) =
      Quotient.mk _ (Φ D'.toBase h'.poincare) :=
    h.mk_pullbackAlong_classifyClass D'.toBase (Quotient.mk _ (Φ D'.toBase h'.poincare))
      (hcut _ _ h'.poincare_mem)
  have natural : Quotient.mk _ (h.poincare.pullbackAlong (postComp g x)) =
      RigidifiedLineBundle.classesMap x (Quotient.mk _ (h.poincare.pullbackAlong g)) :=
    congrArg Subtype.val (h.representableBy.homEquiv_comp
      (schemeHomOverToOverHom x) (schemeHomOverToOverHom g))
  rw [universal] at natural
  have image : (Quotient.mk _ (h.poincare.pullbackAlong (postComp g x)) :
      RigidifiedLineBundle.Classes c ε t) = Quotient.mk _ (Φ t M) := by
    calc
      _ = Quotient.mk _ ((Φ D'.toBase h'.poincare).pullbackAlong x) := natural
      _ = Quotient.mk _ (Φ t (h'.poincare.pullbackAlong x)) :=
        Quotient.sound (hnat x h'.poincare)
      _ = _ := Quotient.sound (hcongr t _ _ (h'.classify_spec t M hM))
  exact h.classify_unique t _ _ (postComp g x) (Quotient.exact image)

theorem transformHom_unique (g : SchemeHomOver D'.toBase D.toBase)
    (hg : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
      (hM : P'.P t M), postComp g (h'.classify t M hM) = h.classify t (Φ t M) (hcut t M hM)) :
    g = transformHom h h' Φ hcut := by
  have image := h.transformPoint h' Φ hcut g hg (schemeHomOverId D'.toBase)
    h'.poincare h'.poincare_mem ⟨h'.poincare.pullbackAlongIdIso⟩
  have e : postComp g (schemeHomOverId D'.toBase) = g := Subtype.ext (Category.id_comp g.val)
  rw [e] at image
  exact h.eq_classifyClass D'.toBase (Quotient.mk _ (Φ D'.toBase h'.poincare))
    (hcut _ _ h'.poincare_mem) g (Quotient.sound image)

end JacobianVarieties.Picard.Proofs.Transform.AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.Transform.AlgebraicGeometry.RelPicard.RepresentsRelSubPic in
theorem _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.existsUnique_hom_of_transform
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicCondition c ε} {P' : SubPicCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P D) (h' : RepresentsRelSubPic c' ε' P' D')
    (Φ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c' ε' t → RigidifiedLineBundle c ε t)
    (hcongr : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (M M' : RigidifiedLineBundle c' ε' t),
      Nonempty (M.L ≅ M'.L) → Nonempty ((Φ t M).L ≅ (Φ t M').L))
    (hnat : ∀ {T T' : Scheme.{u}}
      {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c' ε' t),
      Nonempty (((Φ t M).pullbackAlong ψ).L ≅ (Φ t' (M.pullbackAlong ψ)).L))
    (hcut : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t),
      P'.P t M → P.P t (Φ t M)) :
    ∃! φ : SchemeHomOver D'.toBase D.toBase,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
        (hM : P'.P t M),
        postComp φ (h'.classify t M hM) = h.classify t (Φ t M) (hcut t M hM) := by
  refine ⟨transformHom h h' Φ hcut, ?_, ?_⟩
  · exact fun t M => postComp_transformHom_classify h h' Φ hcut hcongr hnat t M
  · exact fun g => transformHom_unique h h' Φ hcut g
