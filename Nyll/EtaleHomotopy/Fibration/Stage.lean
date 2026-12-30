/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.CocycleRealization
public import Nyll.EtaleHomotopy.Fibration.Effective
public import Nyll.EtaleHomotopy.Fibration.Gauge

/-!
# Geometric realization at a pointed hypercover

The geometric surjectivity in Friedlander, Proposition 5.6.
Every edge cocycle on the connected components of the diagonal
is the transport cocycle of a pointed principal fibration framed
over the given hypercover. This complements the gauge criterion
for pointed isomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  [LocallyNoetherianLevels X]

/-- Realization of an edge cocycle by an unpointed principal fibration with a frame. -/
theorem PrincipalFibration.exists_frame_cocycle (U : SimplicialHypercover X)
    (c : EdgeCocycle G (components.obj U.diagonal)) :
    ∃ P : PrincipalFibration G X, ∃ C : P.descent.Frame U.augmentation, C.cocycle = c := by
  have := LocallyNoetherianLevels.level (X := X) (op ⦋0⦌)
  have := LocallyNoetherianLevels.level (X := X) (op ⦋1⦌)
  have hv := LocallyOfFiniteType.isLocallyNoetherian ((U.row (op ⦋0⦌)).π 1 trivial)
  have : IsLocallyNoetherian ((U.row (op ⦋0⦌)).simplicial _⦋1⦌) := hv
  have : IsLocallyNoetherian (U.vertices _⦋1⦌) :=
    LocallyOfFiniteType.isLocallyNoetherian (U.vertexMap.app (op ⦋1⦌))
  have := (U.row (op ⦋0⦌)).surjective_zero
  let v := EdgeCocycle.vertical U c
  obtain ⟨R⟩ := ((U.row (op ⦋0⦌)).coverCocycle v.labels v.labels_cocycle).nonempty_realization
  obtain ⟨D, C, hc⟩ := EdgeCocycle.exists_descent_frame U c R
  obtain ⟨P, F, hf⟩ := PrincipalFibration.exists_frame_of_descent U D C
  exact ⟨P, F, hf.trans hc⟩

namespace PointedFibration

/-- Realize the cocycle itself, including the prescribed lift of the base point. -/
theorem exists_frame_cocycle (x : T ⟶ X _⦋0⦌) (U : SimplicialHypercover X)
    (u : T ⟶ U.diagonal _⦋0⦌) (hu : u ≫ U.augmentation.app (op ⦋0⦌) = x)
    (c : EdgeCocycle G (components.obj U.diagonal)) :
    ∃ P : PointedFibration G x, ∃ C : P.Frame U u, C.cocycle = c := by
  obtain ⟨P, C, hc⟩ := PrincipalFibration.exists_frame_cocycle U c
  obtain ⟨Q, F, hf⟩ := exists_frame_of_principal x U u hu P C
  exact ⟨Q, F, hf.trans hc⟩

end PointedFibration

end EtaleHomotopy
