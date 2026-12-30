/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.RigidClassification

/-!
# Changing the structure group in the classification

Postcomposing a homomorphism out of the étale fundamental pro-group
by a group homomorphism changes the transition functions by that
homomorphism. The resulting class can be computed using any framing,
and admits a framing over the very same rigid hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedBase

open PointedFibration

variable {P : PointFamily.{u}} {i : P.ι} (X : PointedBase P i)
  [(components.obj X.right.obj).IsPreconnected] {G H K : Type u} [Group G] [Group H] [Group K]
  (φ : G →* H)

/-- Change of structure group on pointed isomorphism classes. -/
def changeGroup (q : Classes G X.basePoint) : Classes H X.basePoint :=
  X.classification H ((X.classification G).symm q ≫ (Pro.const _).map (GrpCat.ofHom φ))

/-- The identity change of group fixes each class. -/
theorem changeGroup_id (q : Classes G X.basePoint) :
    X.changeGroup (MonoidHom.id G) q = q := by
  unfold changeGroup
  change X.classification G ((X.classification G).symm q ≫
    (Pro.const _).map (𝟙 (GrpCat.of G))) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Equiv.apply_symm_apply]

/-- Two successive changes of group act by their composite. -/
theorem changeGroup_comp (ψ : H →* K) (q : Classes G X.basePoint) :
    X.changeGroup ψ (X.changeGroup φ q) = X.changeGroup (ψ.comp φ) q := by
  unfold changeGroup
  rw [Equiv.symm_apply_apply, Category.assoc, ← CategoryTheory.Functor.map_comp]
  rfl

/-- A frame obtained by applying the group homomorphism to every edge label
represents the change of structure group. -/
theorem changeGroup_frame (U : HRR P X.right.obj)
    {Q : PointedFibration G X.basePoint} {R : PointedFibration H X.basePoint}
    (C : Q.Frame (HRR.ordinary X.right U) (X.lift U))
    (D : R.Frame (HRR.ordinary X.right U) (X.lift U))
    (e : D.cocycle = C.cocycle.map φ) :
    X.changeGroup φ Q.isoClass = R.isoClass := by
  unfold changeGroup
  rw [← X.classification_frame U C, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (X.classification_frame U D)
  apply congrArg (X.classification H)
  exact (ProSSet.edgeRepresentation_map X.etaleType C.cocycle φ).symm.trans
    (congrArg (ProSSet.edgeRepresentation X.etaleType U) e.symm)

/-- Geometric description on any chosen rigid hypercover. The homomorphism
acts on each transition function, and a pointed fibration with the resulting
frame exists on the original simplicial scheme. -/
theorem changeGroup_iff (U : HRR P X.right.obj)
    {Q : PointedFibration G X.basePoint} (C : Q.Frame (HRR.ordinary X.right U) (X.lift U))
    (q : Classes H X.basePoint) :
    X.changeGroup φ Q.isoClass = q ↔ ∃ (R : PointedFibration H X.basePoint)
      (D : R.Frame (HRR.ordinary X.right U) (X.lift U)),
      D.cocycle = C.cocycle.map φ ∧ R.isoClass = q := by
  constructor
  · intro h
    obtain ⟨R, D, e⟩ := exists_frame_cocycle X.basePoint (HRR.ordinary X.right U)
      (X.lift U) (X.lift_augmentation U) (C.cocycle.map φ)
    exact ⟨R, D, e, (X.changeGroup_frame φ U C D e).symm.trans h⟩
  · rintro ⟨R, D, e, rfl⟩
    exact X.changeGroup_frame φ U C D e

variable {X} {Y : PointedBase P i} [(components.obj Y.right.obj).IsPreconnected]

/-- Pullback of pointed fibrations commutes with change of structure group. -/
theorem changeGroup_pullback (f : X ⟶ Y) (q : Classes G Y.basePoint) :
    X.changeGroup φ (pullbackClass f.right.hom (x := X.basePoint) (StructuredArrow.w f) q) =
      pullbackClass f.right.hom (x := X.basePoint) (StructuredArrow.w f) (Y.changeGroup φ q) := by
  obtain ⟨ρ, rfl⟩ := (Y.classification G).surjective q
  unfold changeGroup
  rw [← classification_naturality, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← classification_naturality, Category.assoc]

end EtaleHomotopy.PointedBase
