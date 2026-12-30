/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AbelianSystemModel
public import Nyll.EtaleHomotopy.Comparison.AssociatedAbelianTransport
public import Nyll.EtaleHomotopy.Comparison.FrameConnected
public import Nyll.EtaleHomotopy.Fibration.Stage

/-!
# Realization of arbitrary abelian coefficient systems

On a connected base all fibers are isomorphic. Realize the resulting
automorphism cocycle by a principal fibration and use its associated
sheaf of abelian groups. This supplies a model over the specified
stage of definition, without passing to a finer hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.AbelianSystemModel

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  [(components.obj X).IsConnected] (U : SimplicialHypercover X)
  (L : LocalSystem (components.obj U.diagonal) Ab.{u})

/-- Every abelian system has a sheaf model, trivialized over the vertices. -/
theorem nonempty : Nonempty (AbelianSystemModel U L) := by
  have := EtaleFrame.connected_diagonal U
  obtain ⟨z⟩ := (inferInstance : Nonempty ((components.obj U.diagonal) _⦋0⦌))
  let A := L.fiber z
  let b (x : (components.obj U.diagonal) _⦋0⦌) : L.fiber x ≅ A :=
    L.monodromy.mapIso (nonempty_iso_of_π₀_eq (Subsingleton.elim
      (SSet.π₀.mk (X := components.obj U.diagonal) x) (SSet.π₀.mk z))).some
  obtain ⟨P, e, he⟩ := PrincipalFibration.exists_frame_cocycle U (L.vertexCocycle b)
  exact ⟨⟨P.associatedAbelianSheaf (MonoidHom.id _), A,
    P.associatedAbelianFrame (MonoidHom.id _) e, P.associatedAbelianSystemIso e L b he⟩⟩

end EtaleHomotopy.AbelianSystemModel
