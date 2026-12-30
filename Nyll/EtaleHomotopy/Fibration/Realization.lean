/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Horizontal
public import Nyll.EtaleHomotopy.Fibration.HypercoverCocycle

/-!
# Recovering a diagonal cocycle from a vertex chart

A realization of the Čech cocycle in degree zero gives the vertex
bundle. Its horizontal isomorphism yields a frame whose two
restrictions are the prescribed vertical and horizontal labels.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Labels

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}

theorem Hypercover.coverCocycle_faces {S : Scheme.{u}} (W : Hypercover S)
    (v : Labels (W.simplicial _⦋1⦌) G)
    (hv : pull (W.simplicial.δ (1 : Fin 3)) v =
      pull (W.simplicial.δ 0) v * pull (W.simplicial.δ 2) v) :
    (W.coverCocycle v hv).c (W.simplicial.δ 1) (W.simplicial.δ 0)
      ((W.face_π 1).trans (W.face_π 0).symm) = v :=
  W.pull_transition v hv ((W.face_π 1).trans (W.face_π 0).symm) (𝟙 _) (𝟙 _) rfl rfl

namespace VertexChart

variable {v : Labels ((U.row (op ⦋0⦌)).simplicial _⦋1⦌) G}
  {a : Labels (U.vertices _⦋1⦌) G}

section

variable {hv : pull ((U.row (op ⦋0⦌)).simplicial.δ (1 : Fin 3)) v =
    pull ((U.row (op ⦋0⦌)).simplicial.δ 0) v * pull ((U.row (op ⦋0⦌)).simplicial.δ 2) v}
  (R : ((U.row (op ⦋0⦌)).coverCocycle v hv).Realization)

/-- Realize the vertex chart by descent from the vertical labels. -/
def ofVertical : VertexChart G U := ⟨R.P, R.s, R.trivializes⟩

theorem hasVertical_ofVertical : (ofVertical R).HasVertical v := by
  let W := U.row (op ⦋0⦌)
  have h := R.transition (W.simplicial.δ 1) (W.simplicial.δ 0)
    ((W.face_π 1).trans (W.face_π 0).symm)
  rw [W.coverCocycle_faces] at h
  exact h

end

variable (A : VertexChart G U) (hv : A.HasVertical v) (h : Square U v a)
  (ha : pull (U.vertices.δ (1 : Fin 3)) a =
    pull (U.vertices.δ 0) a * pull (U.vertices.δ 2) a)

/-- The section of the descended vertex bundle frames its principal descent data. -/
def frame : (A.descent hv h ha).Frame U.augmentation := ⟨A.s, A.trivializes.over⟩

theorem word_vertical :
    pull (U.verticalIn.app (op ⦋1⦌)) (A.frame hv h ha).word = v := by
  apply A.principal.free ((U.row (op ⦋0⦌)).simplicial.δ 0 ≫ A.s)
  exact (A.frame hv h ha).vertical_transition.trans
    (show A.P.shift ((U.row (op ⦋0⦌)).simplicial.δ 0 ≫ A.s) v = _ from hv).symm

theorem word_horizontal :
    pull (U.horizontalIn.app (op ⦋1⦌)) (A.frame hv h ha).word = a :=
  (A.frame hv h ha).horizontal_carries.unique (A.rel_horizontal hv h)

end VertexChart

end EtaleHomotopy
