/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Mathlib.Util.WithWeakNamespace

/-!
# Tensor products under Picard classification
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.ClassifyTensor

universe u


open _root_.CategoryTheory
open _root_.CategoryTheory.MonoidalCategory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.RelPicard
open _root_.NeronModelInfra
open _root_.GoodReductionJacobian


open scoped CategoryTheory.MonObj

with_weak_namespace _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic
theorem classify_tensor
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {P : SubPicGroupCondition c ε} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε P.toSubPicCondition D)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (L M : RigidifiedLineBundle c ε t)
    (hL : P.P t L) (hM : P.P t M) :
    h.classify t (L.tensor M) (P.tensor_mem t L M hL hM) =
      h.relativeGroupLaw.mul t (h.classify t L hL) (h.classify t M hM) := by
  let _ := h.relativeGroupLaw.pointGroup t
  let _ := P.commGroupObj (Opposite.op (Over.mk t))
  let e := h.pointMulEquiv t
  have classifyClass (N : RigidifiedLineBundle c ε t) (hN : P.P t N) :
      e (h.classify t N hN) = ⟨Quotient.mk _ N, hN⟩ :=
    Subtype.ext (Quotient.sound (h.classify_spec t N hN))
  apply e.injective
  change _ = e (h.classify t L hL * h.classify t M hM)
  rw [map_mul, classifyClass, classifyClass, classifyClass]
  rfl
end JacobianVarieties.Picard.Proofs.ClassifyTensor
end ProofImplementation
