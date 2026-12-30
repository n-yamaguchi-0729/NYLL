/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Obstruction
public import Nyll.EtaleHomotopy.Fibration.PointedInitial

/-!
# Pointed obstruction to noetherian refinement

Forgetting a geometric basepoint is initial. Consequently an initial
family of pointed noetherian hypercovers would refine the parity
hypercover after forgetting the basepoint, contradicting unboundedness
of its lifts. The example can be taken over a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Parity

/-- No family of noetherian hypercovers can be initial over the binary simplicial scheme. -/
theorem not_initial_of_noetherian {S : Scheme.{u}} [Nonempty S]
    {J : Type*} [Category* J] (F : J ⥤ SimplicialHR (base S))
    (h : ∀ i, (F.obj i).as.Noetherian) : ¬ F.Initial := by
  intro hf
  obtain ⟨A⟩ := (inferInstance : Nonempty (CostructuredArrow F (SimplicialHR.obj (cover S))))
  exact (no_refinement (h A.left)).false A.hom

/-- The pointed inclusion fails initiality for every geometric basepoint. -/
theorem not_initial_pointed {S : Scheme.{u}} [Nonempty S] {P : PointFamily.{u}} {i : P.ι}
    (x : P.spec i ⟶ base S _⦋0⦌) : ¬ (noetherianPointedHypercover x).ι.Initial := by
  intro h
  let F := (noetherianPointedHypercover x).ι ⋙ PointedHR.forget x
  exact not_initial_of_noetherian F (fun i => i.property) inferInstance

end Parity

end EtaleHomotopy
