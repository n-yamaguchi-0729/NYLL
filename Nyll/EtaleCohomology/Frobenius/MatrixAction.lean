/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.ContinuousCoefficients
public import Nyll.EtaleCohomology.Frobenius.BlockAction
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Instances.Matrix

/-!
# Coordinates for an action with continuous coefficients

The matrix action defined by a linear equivalence is continuous and has
the same characteristic polynomials. Relations defining the geometric
coinvariants are transported along the same equivalence.
-/

@[expose] public noncomputable section

open Stacks.EtaleCohomology Representation
open scoped Matrix

namespace EtaleCohomology

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) {r : ℕ} (e : V ≃ₗ[k] Fin r → k)

/-- Coordinates of a representation in a specified basis. -/
def matrixAction : G →* GL (Fin r) k :=
  MonoidHom.toHomUnits (Matrix.toLinAlgEquiv'.symm.toRingEquiv.toMonoidHom.comp
    ((e.conjAlgEquiv k).toRingEquiv.toMonoidHom.comp ρ))

/-- The matrix in the given coordinates. -/
theorem matrixAction_val (g : G) :
    (matrixAction ρ e g).val = LinearMap.toMatrix' (e.conj (ρ g)) := rfl

/-- Coordinate change intertwines the two actions. -/
theorem matrixAction_apply (g : G) (v : V) :
    (matrixAction ρ e g).val *ᵥ e v = e (ρ g v) := by
  rw [matrixAction_val]
  change (LinearMap.toMatrix' (e.conj (ρ g))).mulVecLin (e v) = _
  rw [LinearMap.mulVecLin_toMatrix']
  change e (ρ g (e.symm (e v))) = _
  rw [e.symm_apply_apply]

/-- Characteristic polynomials of all elements are preserved. -/
theorem matrixAction_charpoly [FiniteDimensional k V] (g : G) :
    (matrixAction ρ e g).val.charpoly = (ρ g).charpoly := by
  rw [matrixAction_val, ← LinearMap.toMatrix_eq_toMatrix', LinearMap.charpoly_toMatrix,
    LinearEquiv.charpoly_conj]

/-- A relation in the coinvariants remains a relation in coordinates. -/
theorem matrixAction_mem_ker (H : Subgroup G) {v : V}
    (h : v ∈ Coinvariants.ker (ρ.comp H.subtype)) :
    e v ∈ Coinvariants.ker ((matrixRepresentation (matrixAction ρ e)).comp H.subtype) := by
  let σ := (matrixRepresentation (matrixAction ρ e)).comp H.subtype
  suffices Coinvariants.ker (ρ.comp H.subtype) ≤ (Coinvariants.ker σ).comap e.toLinearMap from
    this h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, x⟩, rfl⟩
  refine Coinvariants.mem_ker_of_eq (ρ := σ) g (e x) _ ?_
  change (matrixAction ρ e g.val).val *ᵥ e x - e x = e (ρ g.val x - x)
  rw [map_sub, matrixAction_apply]

/-- Continuity can be checked entirely on scalar coefficients. -/
theorem continuous_matrixAction [TopologicalSpace k] [TopologicalSpace G] [ContinuousInv G]
    (hρ : ContinuousCoefficients ρ) : Continuous (matrixAction ρ e) := by
  have hc : Continuous fun g => (matrixAction ρ e g).val := by
    refine continuous_matrix fun i j => ?_
    exact hρ (e.symm (Pi.single j 1)) ((LinearMap.proj i).comp e.toLinearMap)
  exact Units.continuous_iff.mpr ⟨hc, hc.comp continuous_inv⟩

end EtaleCohomology
