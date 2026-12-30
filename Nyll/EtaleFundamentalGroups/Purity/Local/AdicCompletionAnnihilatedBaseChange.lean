/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.Local.AdicCompletionQuotient
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
import StacksFrontier.Algebra.Module.IPowerTorsion.ScalarExtension

/-!
# Base change of modules annihilated by the adic ideal

The first, torsion-level input to formal gluing is that extension of scalars
from a ring to its adic completion does not change a module annihilated by the
adic ideal. The comparison follows from Stacks Tag 0BNK and applies to
modules annihilated by any power of the ideal.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe u v

open scoped TensorProduct

variable {R : Type u} [CommRing R]
variable (I : Ideal R)
variable {M : Type v} [AddCommGroup M] [Module R M]

/-- If `M` is annihilated by `I ^ n`, then the canonical map to its base
change along the `I`-adic completion is bijective. -/
theorem adicCompletion_tensorProduct_mk_bijective_of_isTorsionBySet_pow
    (hI : I.FG) (n : ℕ)
    (hM : Module.IsTorsionBySet R M (I ^ n : Ideal R)) :
    Function.Bijective
      (TensorProduct.mk R (AdicCompletion I R) M 1) := by
  have hTorsion (m : M) : ∃ k : ℕ, ∀ a ∈ I ^ k, a • m = 0 :=
    ⟨n, fun a ha => @hM m ⟨a, ha⟩⟩
  have hb := (TensorProduct.comm R M (AdicCompletion I R)).bijective.comp
    ((tensorProduct_mk_bijective_of_ideal_power_torsion.{u,u,v} R I M hTorsion).2 hI)
  change Function.Bijective (fun m : M => (1 : AdicCompletion I R) ⊗ₜ[R] m)
  simpa only [Function.comp_def, TensorProduct.mk_apply, TensorProduct.comm_tmul] using hb

/-- The canonical linear equivalence for a module annihilated by a power of
the adic ideal. -/
noncomputable def adicCompletionTensorEquivOfIsTorsionBySetPow
    (hI : I.FG) (n : ℕ)
    (hM : Module.IsTorsionBySet R M (I ^ n : Ideal R)) :
    M ≃ₗ[R] AdicCompletion I R ⊗[R] M :=
  LinearEquiv.ofBijective
    (TensorProduct.mk R (AdicCompletion I R) M 1)
    (adicCompletion_tensorProduct_mk_bijective_of_isTorsionBySet_pow
      I hI n hM)

@[simp]
theorem adicCompletionTensorEquivOfIsTorsionBySetPow_apply
    (hI : I.FG) (n : ℕ)
    (hM : Module.IsTorsionBySet R M (I ^ n : Ideal R)) (m : M) :
    adicCompletionTensorEquivOfIsTorsionBySetPow I hI n hM m =
      1 ⊗ₜ[R] m :=
  rfl

end EtaleFundamentalGroups

end
