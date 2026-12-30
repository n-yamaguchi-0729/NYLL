/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Realization
public import Nyll.EtaleHomotopy.Fibration.Pointed

/-!
# From vertical descent to the diagonal cocycle

The two restrictions of a diagonal cocycle determine it. Realizing
its vertical restriction over the scheme of vertices and descending
the horizontal isomorphism thus realizes the full diagonal cocycle.
The equivalence of principal descent data with principal fibrations
then provides a simplicial fibration with the prescribed marked lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Labels

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}

namespace EdgeCocycle

variable (U : SimplicialHypercover X) (c : EdgeCocycle G (components.obj U.diagonal))
  [IsLocallyNoetherian ((U.row (op ⦋0⦌)).simplicial _⦋1⦌)]
  [IsLocallyNoetherian (U.vertices _⦋1⦌)]

theorem labels_square :
    VertexChart.Square U (vertical U c).labels (horizontal U c).labels :=
  LocallyConstant.ext fun z => diagonal_square U c (ConnectedComponents.mk z)

/-- It suffices to realize the Čech cocycle on the zeroth row. -/
theorem exists_descent_frame
    (R : ((U.row (op ⦋0⦌)).coverCocycle (vertical U c).labels
      (vertical U c).labels_cocycle).Realization) :
    ∃ D : PrincipalDescent G X, ∃ C : D.Frame U.augmentation, C.cocycle = c := by
  let A := VertexChart.ofVertical R
  have hv := VertexChart.hasVertical_ofVertical R
  have h := labels_square U c
  have ha := (horizontal U c).labels_cocycle
  refine ⟨A.descent hv h ha, A.frame hv h ha, ?_⟩
  apply diagonal_ext U
  · apply EdgeCocycle.ext
    funext z
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
    exact congrArg (fun b : Labels ((U.row (op ⦋0⦌)).simplicial _⦋1⦌) G => b z)
      (A.word_vertical hv h ha)
  · apply EdgeCocycle.ext
    funext z
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
    exact congrArg (fun b : Labels (U.vertices _⦋1⦌) G => b z) (A.word_horizontal hv h ha)

end EdgeCocycle

theorem PrincipalFibration.exists_frame_of_descent (U : SimplicialHypercover X)
    (D : PrincipalDescent G X) (C : D.Frame U.augmentation) :
    ∃ P : PrincipalFibration G X, ∃ F : P.descent.Frame U.augmentation, F.cocycle = C.cocycle := by
  refine ⟨D.extend, C.map D.counit.inv, ?_⟩
  apply EdgeCocycle.ext
  funext z
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe z
  exact congrArg (fun b : Labels (U.diagonal _⦋1⦌) G => b z) (C.word_map D.counit.inv)

theorem PointedFibration.exists_frame_of_principal (x : T ⟶ X _⦋0⦌) (U : SimplicialHypercover X)
    (u : T ⟶ U.diagonal _⦋0⦌) (hu : u ≫ U.augmentation.app (op ⦋0⦌) = x)
    (P : PrincipalFibration G X) (C : P.descent.Frame U.augmentation) :
    ∃ Q : PointedFibration G x, ∃ F : Q.Frame U u, F.cocycle = C.cocycle := by
  let Q : PointedFibration G x :=
    { toPrincipalFibration := P
      point := u ≫ C.s
      over_point := (Category.assoc _ _ P.descent.p).trans
        ((congrArg (u ≫ ·) C.over).trans hu) }
  exact ⟨Q, ⟨C, rfl⟩, rfl⟩

end EtaleHomotopy
