/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.ClassPullback
public import Nyll.EtaleHomotopy.Fibration.ProRestriction
public import Nyll.EtaleHomotopy.Fibration.PointedComparison
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgePro

/-!
# Fundamental group classification on the rigid étale type

The map from pointed ordinary hypercovers to the rigid presentation is
an isomorphism on the fundamental pro-group. The resulting bijection of
Proposition 5.6 can be computed using any rigid stage carrying a frame.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedBase

open PointedFibration

variable {P : PointFamily.{u}} {i : P.ι} (X : PointedBase P i)
  [(components.obj X.right.obj).IsPreconnected] {G : Type u} [Group G]

/-- Restricting the universal pointed system to rigid stages preserves the pro-group. -/
theorem isIso_π₁_comparison : IsIso (homotopyProπ₁.map X.comparison) :=
  PointedHR.isIso_π₁_reindex (P.pt i) X.toPointedHR X.coversVertices

/-- Homomorphisms out of the rigid étale fundamental pro-group classify pointed
principal fibrations on the base. -/
def classification (G : Type u) [Group G] :
    (ProSSet.π₁.obj X.etaleType ⟶ (Pro.const _).obj (GrpCat.of G)) ≃ Classes G X.basePoint :=
  PointedHR.classification (P.pt i) X.toPointedHR X.coversVertices G

/-- A normalized frame computes the class of the homomorphism it represents. -/
theorem classification_frame (U : HRR P X.right.obj) {Q : PointedFibration G X.basePoint}
    (C : Q.Frame (HRR.ordinary X.right U) (X.lift U)) :
    X.classification G (ProSSet.edgeRepresentation X.etaleType U C.cocycle) = Q.isoClass := by
  let D : Framed G (X.pointedCover U) := ⟨Q, C⟩
  refine Eq.trans ?_ (PointedHR.classification_stage (P.pt i) X.toPointedHR
    X.coversVertices U D.toClass)
  apply congrArg (X.classification G)
  apply congrArg (Pro.toConstEquiv _ _).symm
  apply congrArg ((ProSSet.π₁.obj X.etaleType).stage U)
  exact GrpCat.hom_ext (stageRepresentation_apply (P.pt i) D).symm

/-- Every homomorphism from the rigid fundamental pro-group can be represented by a
frame on a single rigid stage. -/
theorem exists_frame_representation
    (ρ : ProSSet.π₁.obj X.etaleType ⟶ (Pro.const _).obj (GrpCat.of G)) :
    ∃ (U : HRR P X.right.obj) (Q : PointedFibration G X.basePoint)
        (C : Q.Frame (HRR.ordinary X.right U) (X.lift U)),
      ProSSet.edgeRepresentation X.etaleType U C.cocycle = ρ := by
  obtain ⟨Q, hQ⟩ := Quotient.exists_rep (X.classification G ρ)
  obtain ⟨U, ⟨C⟩⟩ :=
    PointedHypercover.CoversVertices.exists_frame X.coversVertices Q (P.pt i)
  exact ⟨U, Q, C, (X.classification G).injective ((X.classification_frame U C).trans hQ)⟩

variable {X} {Y : PointedBase P i} [(components.obj Y.right.obj).IsPreconnected]

/-- The classification commutes with pullback along a pointed map of simplicial schemes. -/
theorem classification_naturality (f : X ⟶ Y)
    (ρ : ProSSet.π₁.obj Y.etaleType ⟶ (Pro.const _).obj (GrpCat.of G)) :
    X.classification G (ProSSet.π₁.map (etaleTypeMap f) ≫ ρ) =
      pullbackClass f.right.hom (x := X.basePoint) (StructuredArrow.w f)
        (Y.classification G ρ) := by
  obtain ⟨V, Q, C, rfl⟩ := Y.exists_frame_representation ρ
  let U := HRR.pull f.right.hom V
  let a := HRR.pullMap f.right.hom V
  let φ := a.toHypercover (PointFamily.covers_levels X.right)
    (PointFamily.covers_levels Y.right)
  have h : X.basePoint ≫ f.right.hom.app (op ⦋0⦌) = Y.basePoint := StructuredArrow.w f
  have e : X.lift U ≫ φ.diagonal.app (op ⦋0⦌) = Y.lift V :=
    ((a.app (op ⦋0⦌)).vertex_app trivial X.hom).trans
      (congrArg ((V.row (op ⦋0⦌)).vertex trivial) h)
  rw [Y.classification_frame]
  refine Eq.trans (congrArg (X.classification G) (ProSSet.edgeRepresentation_pullback
    X.etaleType (etaleTypeMap f) (i := U) (a := stageMap f a) rfl C.cocycle).symm) ?_
  have eq := X.classification_frame U (C.pullback h φ e (X.lift_augmentation U))
  refine Eq.trans ?_ eq
  apply congrArg (X.classification G)
  apply congrArg (ProSSet.edgeRepresentation X.etaleType U)
  exact (C.cocycle_pullback h φ e (X.lift_augmentation U)).symm

end EtaleHomotopy.PointedBase
