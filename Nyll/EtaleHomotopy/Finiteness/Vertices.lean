/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.PointedInitial
public import Nyll.EtaleHomotopy.Fibration.PointedDiagram
public import Nyll.EtaleHomotopy.Hypercover.Cech

/-!
# The vertex covering condition for noetherian hypercovers

Initiality at the zeroth row suffices for the vertex covering condition
of Corollary 5.7. Evaluate a refinement of a Čech hypercover at its
zeroth vertical degree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}

/-- The vertex covering condition follows from initiality in horizontal
degree zero. -/
theorem PointedHypercover.coversVertices_of_initial {x : T ⟶ X _⦋0⦌}
    {I : Type*} [Category* I] (D : I ⥤ PointedHR x)
    (h : (D ⋙ PointedHR.forget x ⋙ SimplicialHR.evaluate X (op ⦋0⦌)).Initial) :
    CoversVertices (fun i => (D.obj i).as) := by
  intro V p _ _
  let E := D ⋙ PointedHR.forget x ⋙ SimplicialHR.evaluate X (op ⦋0⦌)
  obtain ⟨A⟩ := (inferInstance : Nonempty (CostructuredArrow E (HR.obj (Hypercover.cech p))))
  obtain ⟨φ, _⟩ := HR.map_surjective ((D.obj A.left).as.cover.row (op ⦋0⦌))
    (Hypercover.cech p) A.hom
  refine ⟨A.left, φ.app 0 trivial ≫ EtaleDiagram.Cech.proj p (n := 0) 0, ?_⟩
  erw [Category.assoc, EtaleDiagram.Cech.proj_p]
  exact (φ.w 0 trivial).trans (Category.comp_id _)

/-- A noetherian pointed stage refines every étale cover of the base vertices. -/
theorem PointedNHR.coversVertices {P : PointFamily.{u}} {i : P.ι}
    (hb : NoetherianLevels X) (x : P.spec i ⟶ X _⦋0⦌) :
    PointedHypercover.CoversVertices (fun U : PointedNHR x => U.obj.as) :=
  PointedHypercover.coversVertices_of_initial (noetherianPointedHypercover x).ι
    (initial_evaluateHR hb x (op ⦋0⦌))

end EtaleHomotopy
