/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Frame
public import Nyll.EtaleHomotopy.Fibration.FirstVertex
public import Nyll.EtaleHomotopy.Fibration.DiagonalCocycle

/-!
# Vertical and horizontal restrictions of a trivialization

Along a vertical edge the base edge is degenerate, so the transport
label compares two lifts of the same point of the vertex scheme.
The horizontal edges recover the transition over the edge scheme
of the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Labels

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G] {T : Scheme.{u}}

namespace SimplicialHypercover

variable (U : SimplicialHypercover X)

@[reassoc]
theorem verticalIn_augmentation_one :
    U.verticalIn.app (op ⦋1⦌) ≫ U.augmentation.app (op ⦋1⦌) =
      (U.row (op ⦋0⦌)).π 1 trivial ≫ X.σ 0 := by
  let a := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
  have h : X.map a = X.σ 0 := congrArg X.map (Subsingleton.elim a (SimplexCategory.σ 0).op)
  rw [← h]
  exact (U.map a).w 1 trivial

@[reassoc]
theorem verticalIn_face (i : Fin 2) :
    U.verticalIn.app (op ⦋1⦌) ≫ U.diagonal.δ i = (U.row (op ⦋0⦌)).simplicial.δ i := by
  rw [← SimplicialObject.δ_naturality, U.verticalIn_zero]
  exact Category.comp_id _

@[reassoc]
theorem horizontalIn_augmentation : U.horizontalIn ≫ U.augmentation = U.vertexMap := by
  apply NatTrans.ext
  funext m
  exact (U.row m).map_π (SimplexCategory.const m.unop ⦋0⦌ 0) trivial trivial

end SimplicialHypercover

namespace PrincipalDescent

variable {D : PrincipalDescent G X} {U : SimplicialHypercover X}

/-- Descent data transport trivially over every degenerate edge. -/
theorem rel_degenerate (D : PrincipalDescent G X) (x : T ⟶ X _⦋0⦌)
    {s : T ⟶ D.Y} (hs : x = s ≫ D.p) : D.Rel (x ≫ X.σ 0) s s := by
  have h : X.map (path (𝟙 (op ⦋0⦌))) = X.σ 0 :=
    congrArg X.map (Subsingleton.elim _ (SimplexCategory.σ 0).op)
  rw [← h]
  apply D.rel_id
  rw [first_zero, X.map_id, Category.comp_id, hs]

namespace Frame

variable (C : Frame D U.augmentation)

/-- Vertical restrictions compare the two pullbacks of the same section. -/
theorem vertical_transition :
    D.shift ((U.row (op ⦋0⦌)).simplicial.δ 0 ≫ C.s)
        (pull (U.verticalIn.app (op ⦋1⦌)) C.word) =
      (U.row (op ⦋0⦌)).simplicial.δ 1 ≫ C.s := by
  have h := C.carries.comp (U.verticalIn.app (op ⦋1⦌))
  rw [U.verticalIn_face_assoc, U.verticalIn_face_assoc, U.verticalIn_augmentation_one] at h
  have hs : (U.row (op ⦋0⦌)).π 1 trivial =
      ((U.row (op ⦋0⦌)).simplicial.δ 1 ≫ C.s) ≫ D.p := by
    erw [Category.assoc, C.over]
    exact ((U.row (op ⦋0⦌)).map_π _ _ _).symm
  exact FaceTransition.Rel.unique_tgt h (D.rel_degenerate _ hs)

/-- The horizontal restriction records transport over the edge scheme. -/
theorem horizontal_carries :
    D.Carries (U.vertexMap.app (op ⦋1⦌)) (U.vertices.δ 1 ≫ C.s) (U.vertices.δ 0 ≫ C.s)
      (pull (U.horizontalIn.app (op ⦋1⦌)) C.word) := by
  let B := C.refine U.horizontalIn U.horizontalIn_augmentation
  have h := B.carries
  have hs : B.s = C.s := by
    change U.horizontalIn.app (op ⦋0⦌) ≫ C.s = _
    erw [U.horizontalIn_zero, Category.id_comp]
  have hw : B.word = _ := C.word_refine U.horizontalIn U.horizontalIn_augmentation
  rw [hs, hw] at h
  exact h

end Frame

end PrincipalDescent

end EtaleHomotopy
