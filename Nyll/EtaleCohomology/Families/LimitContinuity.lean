/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.ContinuousCoefficients
public import Nyll.EtaleCohomology.Lefschetz.LocalizedInvariants
public import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuity of monodromy after rationalization

Equip the integral group with the topology induced by its projections.
A finite free presentation is a continuous surjection from a compact
space, so integral linear maps to the coefficient field are continuous.
Torsion in the integral group does not affect the argument.
-/

public section

open scoped TensorProduct
open Topology EtaleCohomology.Lefschetz

namespace EtaleCohomology.Families

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem continuous_smul_of_pow_eq_zero {M : Type*} [AddCommGroup M]
    [Module ℤ_[ℓ] M] [TopologicalSpace M] (n : ℕ) (x : M) (hx : ℓ ^ n • x = 0) :
    Continuous (fun a : ℤ_[ℓ] => a • x) := by
  rw [continuous_iff_continuousAt]
  intro a
  have hp : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  refine (continuousAt_const (y := a • x)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds a (zpow_pos hp (-(n : ℤ)))] with b hb
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton] at hb
  obtain ⟨c, hc⟩ := hb
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hx, smul_zero]

private theorem continuous_presentation {M : Type*} [AddCommGroup M]
    [Module ℤ_[ℓ] M] [TopologicalSpace M] [ContinuousAdd M] {d : ℕ}
    (p : (Fin d → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] M)
    (hc : ∀ x : M, Continuous fun a : ℤ_[ℓ] => a • x) : Continuous p := by
  let b := Pi.basisFun ℤ_[ℓ] (Fin d)
  have he (x : Fin d → ℤ_[ℓ]) : ∑ i, x i • p (b i) = p x := by
    have h := congrArg p (b.sum_repr x)
    simp only [b, map_sum, map_smul, Pi.basisFun_repr] at h
    exact h
  exact (continuous_finsetSum Finset.univ (fun i _ =>
    (hc (p (b i))).comp (continuous_apply i))).congr he

variable {V : Type*} [AddCommGroup V] [Module ℤ_[ℓ] V] [Module.Finite ℤ_[ℓ] V]
    {M : ℕ → Type*} [∀ r, AddCommGroup (M r)] [∀ r, Module ℤ_[ℓ] (M r)]
    (π : ∀ r, V →ₗ[ℤ_[ℓ]] M r)
    (hπ : Function.Injective fun x : V => fun r => π r x)
    (hM : ∀ r, ∀ x : M r, ℓ ^ (r + 1) • x = 0)
    {G : Type*} [TopologicalSpace G]

include hπ hM in
/-- Integral functions with locally constant finite projections have
continuous coefficients after applying a rational-valued linear form. -/
theorem continuous_of_locallyConstant_projections (f : G → V)
    (hf : ∀ r, IsLocallyConstant fun g => π r (f g)) (u : V →ₗ[ℤ_[ℓ]] ℚ_[ℓ]) :
    Continuous fun g => u (f g) := by
  let : ∀ r, TopologicalSpace (M r) := fun _ => ⊥
  let : ∀ r, DiscreteTopology (M r) := fun _ => ⟨rfl⟩
  let i : V → ∀ r, M r := fun x r => π r x
  let : TopologicalSpace V := TopologicalSpace.induced i inferInstance
  have hi : IsEmbedding i := hπ.isEmbedding_induced
  have := hi.t2Space
  have hf' : Continuous f := hi.continuous_iff.mpr (continuous_pi fun r => (hf r).continuous)
  obtain ⟨d, p, hp⟩ := Module.Finite.exists_fin' ℤ_[ℓ] V
  have hc : Continuous p := hi.continuous_iff.mpr (continuous_pi fun r =>
    continuous_presentation ((π r).comp p) fun x =>
      continuous_smul_of_pow_eq_zero (r + 1) x (hM r x))
  have hu : Continuous u := by
    apply (IsQuotientMap.of_surjective_continuous hp hc).continuous_iff.mpr
    refine continuous_presentation (u.comp p) fun x => ?_
    exact PadicInt.isOpenEmbedding_coe.continuous.mul continuous_const
  exact hu.comp hf'

include hπ hM in
/-- The action on the rational vector space has continuous scalar
coefficients if its integral action is continuous at each finite level. -/
theorem continuousCoefficients_scalarExtension [Group G] (ρ : Representation ℤ_[ℓ] G V)
    (hc : ∀ r x, IsLocallyConstant fun g => π r (ρ g x)) :
    ContinuousCoefficients (scalarExtension ℚ_[ℓ] ρ) := by
  intro x u
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul a x =>
    let t := (u.restrictScalars ℤ_[ℓ]).comp (TensorProduct.mk ℤ_[ℓ] ℚ_[ℓ] V a)
    exact continuous_of_locallyConstant_projections π hπ hM (fun g => ρ g x)
      (fun r => hc r x) t

end EtaleCohomology.Families
