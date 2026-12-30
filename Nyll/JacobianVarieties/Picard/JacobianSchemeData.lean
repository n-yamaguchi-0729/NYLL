/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Designation

/-! # Pointed realizations of a given additive group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace MilneJVScheme

variable {k : Type u} [Field k]

/-- A relative Picard scheme with a specified group of points. -/
structure RelativePicardSchemeData (A : Type*) [AddCommGroup A]
    {C T : Scheme.{u}} (c : C ⟶ Spec (.of k)) (σ : T ⟶ Spec (.of k)) where
  /-- The pointed scheme. -/
  D : RelativePic0Designation k c
  /-- Smoothness, properness and connectedness of the family. -/
  geometry : SmoothProperConnectedFamily D.toBase
  /-- Group law on the family. -/
  L : RelativeGroupLaw k D.toBase
  /-- Identification with the specified group of points. -/
  bridge : AvatarSchemeBridge A D L σ

theorem RelativePicardSchemeData.hAbel {A : Type*} [AddCommGroup A]
    {C T : Scheme.{u}} {c : C ⟶ Spec (.of k)} {σ : T ⟶ Spec (.of k)}
    (X : RelativePicardSchemeData A c σ) : AbelianSchemePropertyBundle k X.D.toBase :=
  X.geometry.withLaw X.L

/-- Construct the scheme data from the underlying core data. -/
def RelativePicardSchemeData.ofCore (A : Type*) [AddCommGroup A]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    {J : Scheme.{u}} (f : J ⟶ Spec (CommRingCat.of k))
    (L : RelativeGroupLaw k f)
    (pts : A ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) f)
    (pts_add : ∀ x y : A, pts (x + y) = L.mul (𝟙 (Spec (CommRingCat.of k))) (pts x) (pts y))
    (hsmooth : Smooth f) (hproper : IsProper f)
    (hconn : ∀ s : Spec (CommRingCat.of k), _root_.IsConnected (f.base ⁻¹' {s})) :
    RelativePicardSchemeData A c (𝟙 (Spec (CommRingCat.of k))) := by
  let _ : Group (SchemeHomOver (𝟙 (Spec (.of k))) f) := L.pointGroup (𝟙 _)
  let e : Multiplicative A ≃* SchemeHomOver (𝟙 _) f :=
    { toEquiv := Multiplicative.toAdd.trans pts
      map_mul' := fun x y => pts_add x.toAdd y.toAdd }
  refine ⟨RelativePic0Designation.ofSection f (pts 0), ⟨hsmooth, hproper, hconn⟩, L, e, ?_⟩
  exact (congrArg Subtype.val (map_one e).symm).trans (Category.id_comp _).symm

end MilneJVScheme

end
