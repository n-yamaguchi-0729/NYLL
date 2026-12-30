/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Connected

/-!
# Connected pieces of a possibly singular proper scheme

The boundary of a pencil need not be smooth. A Noetherian boundary
over the ground field still splits into finitely many disjoint open
and closed pieces. A piece need not be geometrically connected.
-/

public section

universe u

open AlgebraicGeometry TopologicalSpace

namespace EtaleCohomology.Lefschetz

variable (X : Scheme.{u}) [IsNoetherian X]

/-- The finitely many irreducible components surject onto connected components. -/
theorem finite_connectedComponents_of_noetherian :
    Finite (ConnectedComponents X) := by
  have : Finite (irreducibleComponents X) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  let a (i : irreducibleComponents X) := i.property.1.nonempty.some
  refine Finite.of_surjective (fun i => ConnectedComponents.mk (a i)) ?_
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  let i : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  refine ⟨i, ConnectedComponents.coe_eq_coe'.mpr ?_⟩
  exact isIrreducible_irreducibleComponent.isConnected.subset_connectedComponent
    mem_irreducibleComponent i.property.1.nonempty.some_mem

/-- A connected open and closed piece over each point of the component space. -/
theorem exists_connected_clopen_pieces :
    ∃ U : ConnectedComponents X → X.Opens,
      (∀ i, ConnectedSpace (U i).toScheme) ∧
      (∀ i, IsClosedImmersion (U i).ι) ∧
      ∀ i x, x ∈ Set.range (U i).ι.base ↔ ConnectedComponents.mk x = i := by
  have := finite_connectedComponents_of_noetherian X
  let U (i : ConnectedComponents X) : X.Opens :=
    ⟨ConnectedComponents.mk ⁻¹' {i},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe i
    change ConnectedSpace ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  · intro i
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact isClosed_singleton.preimage ConnectedComponents.continuous_coe
  · intro i x
    rw [Scheme.Opens.range_ι]
    rfl

end EtaleCohomology.Lefschetz
