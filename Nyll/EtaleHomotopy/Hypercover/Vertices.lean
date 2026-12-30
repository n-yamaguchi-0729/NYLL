/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Simplicial

/-!
# Rigid vertices and the augmentation in degree zero

Over a geometric point the chosen lift determines a distinguished vertex.
These vertices are preserved by every rigid morphism over the given base map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram

variable {P : PointFamily.{u}} {X Y : Scheme.{u}} {I : ℕ → Prop} [Downward I]
  {U : RigidDiagram P X I} {V : RigidDiagram P Y I} {f : X ⟶ Y}

open EtaleDiagram

/-- The lift of a geometric point through the zeroth augmentation. -/
def vertex (U : RigidDiagram P X I) (h : I 0) {i : P.ι} (x : P.spec i ⟶ X) :
    P.spec i ⟶ U.obj 0 h :=
  (U.cover 0 h).lift (x ≫ (U.prior 0 h).matchingZeroIso.inv)

@[reassoc (attr := simp)]
theorem vertex_π (U : RigidDiagram P X I) (h : I 0) {i : P.ι} (x : P.spec i ⟶ X) :
    U.vertex h x ≫ U.π 0 h = x := by
  rw [← U.comparison_π 0 h, vertex, (U.cover 0 h).lift_comp_assoc, Category.assoc]
  exact (congrArg (x ≫ ·) (U.prior 0 h).matchingZeroIso.inv_hom_id).trans (Category.comp_id _)

/-- Naturality of the distinguished lift over a geometric point. -/
@[reassoc]
theorem Hom.vertex_app (φ : U.Hom V f) (h : I 0) {i : P.ι} (x : P.spec i ⟶ X) :
    U.vertex h x ≫ φ.app 0 h = V.vertex h (x ≫ f) := by
  rw [vertex, vertex, (φ.isHom 0 h).lift_comp]
  apply congrArg (V.cover 0 h).lift
  apply (cancel_mono (V.prior 0 h).matchingπ).mp
  rw [Category.assoc, EtaleDiagram.Hom.matchingMap_π, ← Category.assoc,
    Category.assoc x (U.prior 0 h).matchingZeroIso.inv]
  change (x ≫ (U.prior 0 h).matchingZeroIso.inv ≫ (U.prior 0 h).matchingZeroIso.hom) ≫ f =
    ((x ≫ f) ≫ (V.prior 0 h).matchingZeroIso.inv) ≫ (V.prior 0 h).matchingZeroIso.hom
  rw [Iso.inv_hom_id, Category.comp_id, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual augmentation, as opposed to the map into a chosen matching object,
is a rigid cover. -/
def vertexCover (U : RigidDiagram P X I) (h : I 0) : RigidCover P (U.π 0 h) where
  etale := U.etale 0 h
  separated := by
    have := (U.cover 0 h).separated
    rw [← U.comparison_π 0 h]
    infer_instance
  lift x := U.vertex h x
  lift_comp := U.vertex_π h
  bijective := by
    let e : P.Point X ≃ P.Point (U.prior 0 h).matching :=
      Equiv.sigmaCongrRight fun _ => (U.prior 0 h).matchingZeroIso.symm.homToEquiv
    exact (U.cover 0 h).bijective.comp e.bijective

/-- A map of rigid hypercovers induces a rigid map of their zeroth augmentations. -/
theorem Hom.vertexCover_isHom (φ : U.Hom V f) (h : I 0) :
    (U.vertexCover h).IsHom (V.vertexCover h) f (φ.app 0 h) :=
  ⟨φ.w 0 h, φ.vertex_app h⟩

end RigidDiagram

end EtaleHomotopy
