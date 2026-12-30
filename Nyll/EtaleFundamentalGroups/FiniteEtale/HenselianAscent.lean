/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.LocalRing.Etale
public import Mathlib.RingTheory.Smooth.Flat
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianFinite
import StacksFrontier.RingTheory.AdicCompletion.FiniteFreeTensor
import StacksFrontier.RingTheory.Henselian.Criteria

/-!
# Henselian ascent for finite étale local algebras over a complete base

For the complete-local chosen-factor argument, Noetherianity is not needed to
make a finite étale local factor Henselian.  Such a factor is finite free over
the base. Tensoring with this factor commutes with adic completion.  Formal unramifiedness then
identifies the extended base maximal ideal with the target maximal ideal.

This is intentionally a theorem, not a global instance: consumers install the
result only for the chosen local factor in scope.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe u v

/-- A finite free module over an adically complete ring is adically complete,
without a Noetherian hypothesis.

Apply the Stacks tensor comparison to the base and the finite free module.
Under the canonical unit equivalences the resulting map sends each element
to its image in the completion. -/
theorem isAdicComplete_of_moduleFinite_of_moduleFree
    {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M]
    (I : Ideal R) [StrongRankCondition R]
    [Module.Finite R M] [Module.Free R M]
    [IsAdicComplete I R] :
    IsAdicComplete I M := by
  let e := TensorProduct.congr (AdicCompletion.ofLinearEquiv I R) (LinearEquiv.refl R M)
  let l := TensorProduct.lid R M
  have h :
      (⇑(AdicCompletion.of I M)) =
        (AdicCompletion.congr I l) ∘ adicCompletionTensorMap I R M ∘ e ∘ l.symm := by
    funext m
    simp only [Function.comp_apply, e, l, TensorProduct.lid_symm_apply,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, adicCompletionTensorMap_tmul,
      AdicCompletion.congr_apply]
    change AdicCompletion.of I M m =
      AdicCompletion.map I (TensorProduct.lid R M).toLinearMap
        (AdicCompletion.map I ((TensorProduct.mk R R M).flip m)
          (AdicCompletion.of I R 1))
    rw [AdicCompletion.map_of, AdicCompletion.map_of]
    change AdicCompletion.of I M m =
      AdicCompletion.of I M ((TensorProduct.lid R M) (TensorProduct.tmul R (1 : R) m))
    rw [TensorProduct.lid_tmul, one_smul]
  apply AdicCompletion.of_bijective_iff.mp
  rw [h]
  exact (AdicCompletion.congr I l).bijective.comp
    ((adicCompletionTensorMap_bijective_of_finite_free I R M).comp
      (e.bijective.comp l.symm.bijective))

/-- A finite étale local algebra over a complete local base is complete
for its own maximal ideal. -/
theorem isAdicComplete_maximalIdeal_of_finiteEtale_of_isLocalHom
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Module.Finite R S] [Algebra.Etale R S] :
    IsAdicComplete (IsLocalRing.maximalIdeal S) S := by
  have : Module.Free R S := Module.free_of_flat_of_isLocalRing
  have hm : (IsLocalRing.maximalIdeal R).map (algebraMap R S) =
      IsLocalRing.maximalIdeal S := Algebra.FormallyUnramified.map_maximalIdeal
  rw [← hm]
  exact (IsAdicComplete.map_algebraMap_iff (I := IsLocalRing.maximalIdeal R)
    (M := S) (S := S)).2 (isAdicComplete_of_moduleFinite_of_moduleFree _)

/-- A finite étale local algebra over a complete local ring is Henselian. -/
theorem henselianLocalRing_of_finiteEtale_local_of_isAdicComplete
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Module.Finite R S] [Algebra.Etale R S] :
    HenselianLocalRing S := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal S) S :=
    isAdicComplete_maximalIdeal_of_finiteEtale_of_isLocalHom (R := R) (S := S)
  exact henselianLocalRing_of_isAdicComplete_maximalIdeal S

end EtaleFundamentalGroups
