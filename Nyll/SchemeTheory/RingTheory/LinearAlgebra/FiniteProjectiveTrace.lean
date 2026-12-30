/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import StacksFrontier.AlgebraicGeometry.Discriminant.DiscriminantIdeal
import StacksFrontier.AlgebraicGeometry.Discriminant.ProjectiveTraceContraction
public import StacksFrontier.RingTheory.TraceElement.ProjectiveTrace

/-!
# Trace on finite projective modules over a commutative ring

The trace is computed on a finite free module of which the given projective
module is a direct summand. Stacks identifies it with contraction, whose rank-one
formula proves cyclicity for maps between two finite projective modules.

This is the degreewise trace needed for bounded complexes of finite projective
modules. Traces of complexes and traces over noncommutative rings are separate
constructions.
-/

@[expose] public section

noncomputable section

open Stacks.Discriminant (finiteProjectiveTrace)

open Module TensorProduct

namespace LinearMap

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
variable [Module.Finite R M] [Module.Projective R M]

@[simp]
theorem projectiveTrace_dualTensorHom (t : Module.Dual R M ⊗[R] M) :
    finiteProjectiveTrace R M (dualTensorHom R M M t) = contractLeft R M t := by
  rw [Stacks.Discriminant.finiteProjectiveTrace_eq_contract,
    dualTensorHomEquiv_symm_dualTensorHom]

attribute [simp] Stacks.Discriminant.finiteProjectiveTrace_smulRight
  Stacks.Discriminant.finiteProjectiveTrace_conj_linearEquiv

variable {R M}
variable {N : Type*} [AddCommGroup N] [Module R N]
variable [Module.Finite R N] [Module.Projective R N]

/-- Cyclicity for maps between different finite projective modules. -/
theorem projectiveTrace_comp_comm (f : M →ₗ[R] N) (g : N →ₗ[R] M) :
    finiteProjectiveTrace R M (g ∘ₗ f) =
      finiteProjectiveTrace R N (f ∘ₗ g) := by
  obtain ⟨t, rfl⟩ :=
    (show Function.Surjective (dualTensorHom R M N) from
      (dualTensorHomEquiv R M N).surjective) f
  induction t using TensorProduct.inductionOn with
  | tmul φ n =>
      have hleft : g ∘ₗ dualTensorHom R M N (φ ⊗ₜ[R] n) = φ.smulRight (g n) := by
        ext m
        exact g.map_smul (φ m) n
      have hright : dualTensorHom R M N (φ ⊗ₜ[R] n) ∘ₗ g = (φ ∘ₗ g).smulRight n := by
        ext m
        rfl
      rw [hleft, hright, Stacks.Discriminant.finiteProjectiveTrace_smulRight,
        Stacks.Discriminant.finiteProjectiveTrace_smulRight, comp_apply]
  | add s t hs ht =>
      rw [map_add, comp_add, add_comp, map_add, map_add, hs, ht]

end LinearMap
