/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup

import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityClassifyTensor

/-! # A tensor-compatible relation on representatives preserves products of points -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace JacobianVarieties.Picard.Proofs.RepresentsRelSubPic_postComp_mul_of_classify_rel.H1

variable {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}

/-- Choose a family for an arbitrary test point before applying a relation to it. -/
theorem represented (h : RepresentsRelSubPic c ε P.toSubPicCondition D) {T : Scheme.{u}}
    (s : T ⟶ Spec (.of R)) (x : SchemeHomOver s D.toBase) :
    ∃ (L : RigidifiedLineBundle c ε s) (m : P.P s L), h.classify s L m = x :=
  ⟨_, P.pullback_mem _ _ x _ h.poincare_mem, (h.classify_unique _ _ _ x ⟨Iso.refl _⟩).symm⟩

end JacobianVarieties.Picard.Proofs.RepresentsRelSubPic_postComp_mul_of_classify_rel.H1

open JacobianVarieties.Picard.Proofs.RepresentsRelSubPic_postComp_mul_of_classify_rel.H1 in
theorem _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.postComp_mul_of_classify_rel
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {P : SubPicGroupCondition c ε} {P' : SubPicGroupCondition c' ε'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    (h' : RepresentsRelSubPic c' ε' P'.toSubPicCondition D')
    (θ : SchemeHomOver D.toBase D'.toBase)
    (Rel : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)),
      RigidifiedLineBundle c ε t → RigidifiedLineBundle c' ε' t → Prop)
    (hθ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c ε t) (hM : P.P t M)
        (N : RigidifiedLineBundle c' ε' t) (hN : P'.P t N),
      Rel t M N → postComp θ (h.classify t M hM) = h'.classify t N hN)
    (htotal : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
      (M : RigidifiedLineBundle c ε t), P.P t M →
      ∃ N : RigidifiedLineBundle c' ε' t, P'.P t N ∧ Rel t M N)
    (htensor : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M₁ M₂ : RigidifiedLineBundle c ε t) (N₁ N₂ : RigidifiedLineBundle c' ε' t),
      Rel t M₁ N₁ → Rel t M₂ N₂ → Rel t (M₁.tensor M₂) (N₁.tensor N₂)) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t D.toBase),
      postComp θ (h.relativeGroupLaw.mul t x y) =
        h'.relativeGroupLaw.mul t (postComp θ x) (postComp θ y) := by
  intro T t x y
  obtain ⟨L, l, rfl⟩ := represented h t x
  obtain ⟨M, m, rfl⟩ := represented h t y
  obtain ⟨A, a, r⟩ := htotal t L l
  obtain ⟨B, b, s⟩ := htotal t M m
  rw [← h.classify_tensor t L M l m, hθ t L l A a r, hθ t M m B b s,
    ← h'.classify_tensor t A B a b]
  exact hθ t _ _ _ _ (htensor t L M A B r s)
