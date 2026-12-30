/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Continuity of the coefficients of geometric representations

Use scalar coefficients so that no topology has to be chosen on a
cohomology group presented as an algebraic tensor product.
-/

@[expose] public section

open Representation

namespace EtaleCohomology

variable {k G A V : Type*} [Field k] [Group G] [TopologicalSpace k] [TopologicalSpace G]
    [AddCommGroup A] [Module k A] [AddCommGroup V] [Module k V]

/-- All scalar matrix coefficients of this action are continuous. -/
def ContinuousCoefficients (ρ : Representation k G V) : Prop :=
  ∀ (x : V) (u : V →ₗ[k] k), Continuous fun g => u (ρ g x)

namespace ContinuousCoefficients

variable {ρ : Representation k G V} (hρ : ContinuousCoefficients ρ)
    (D : Submodule k V) (hd : ∀ g, D ≤ D.comap (ρ g))

include hρ in
/-- Extend the coefficient functional to the ambient space. -/
theorem subrepresentation : ContinuousCoefficients (ρ.subrepresentation D hd) := by
  intro x u
  obtain ⟨v, rfl⟩ := u.exists_extend
  exact hρ x.val v

include hρ in
/-- A lift of the source vector suffices on a quotient. -/
theorem quotient : ContinuousCoefficients (ρ.quotient D hd) := by
  intro x u
  obtain ⟨x, rfl⟩ := D.mkQ_surjective x
  exact hρ x (u.comp D.mkQ)

variable [IsTopologicalRing k] [ContinuousInv G] [FiniteDimensional k A]

include hρ in
/-- The action on linear maps has continuous coefficients. -/
theorem linHom {τ : Representation k G A} (hτ : ContinuousCoefficients τ) :
    ContinuousCoefficients (Representation.linHom τ ρ) := by
  intro f u
  let b := Module.finBasis k A
  let s (i) : V →ₗ[k] (A →ₗ[k] V) := LinearMap.smulRightₗ (b.coord i)
  have hsum (t : A →ₗ[k] V) : ∑ i, s i (t (b i)) = t := by
    refine LinearMap.ext fun a => ?_
    have h := congrArg t (b.sum_repr a)
    rw [map_sum] at h
    simp only [map_smul] at h
    rw [LinearMap.sum_apply]
    exact h
  have he (g : G) : u (Representation.linHom τ ρ g f) =
      ∑ i, ∑ j, b.coord j (τ g⁻¹ (b i)) * (u.comp (s i)) (ρ g (f (b j))) := by
    conv_lhs => rw [← hsum (Representation.linHom τ ρ g f), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change u (s i (ρ g (f (τ g⁻¹ (b i))))) = _
    conv_lhs => rw [← b.sum_repr (τ g⁻¹ (b i))]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.comp_apply, Module.Basis.coord_apply]
  simp_rw [he]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hτ (b i) (b.coord j)).comp continuous_inv).mul (hρ (f (b j)) (u.comp (s i)))

end ContinuousCoefficients
end EtaleCohomology
