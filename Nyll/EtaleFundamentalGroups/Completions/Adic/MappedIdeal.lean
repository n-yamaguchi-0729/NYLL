/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.TransferInstance
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.RingTheory.AdicCompletion.CompletionMap
import StacksFrontier.RingTheory.AdicCompletion.FiniteFreeTensor
public import StacksFrontier.RingTheory.AdicCompletion.OfTensorProductBijective
public import StacksFrontier.RingTheory.AdicCompletion.QuotEquivMapPow

/-!
# Module completion and completion at the mapped ideal

For an `R`-algebra `S` and an ideal `I` of `R`, the module completion used by
`AdicCompletion.ofTensorProduct` is built from the quotients
`S / I^n S`.  The ring completion of `S` at the mapped ideal is built from
the same quotients, viewed as quotients by ideals of `S`.  The Stacks
comparison identifies these towers and their limits. We use it to compare
the completed-base algebra structures.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open TensorProduct

universe uR uS

variable {R : Type uR} [CommRing R]
variable {S : Type uS} [CommRing S] [Algebra R S]

variable (I : Ideal R)

local instance completedBaseComparisonAlgebra :
    Algebra (AdicCompletion I R)
      (AdicCompletion (I.map (algebraMap R S)) S) :=
  (AdicCompletion.completionMap (B := S) I).toRingHom.toAlgebra

local instance completedBaseComparisonIsScalarTower :
    IsScalarTower R (AdicCompletion I R)
      (AdicCompletion (I.map (algebraMap R S)) S) :=
  IsScalarTower.of_algebraMap_eq fun r ↦
    ((AdicCompletion.completionMap (B := S) I).commutes r).symm

/-- The finite-level comparison intertwines the existing completed-base
scalar action on the module completion with multiplication by the canonical
completed-base map on the mapped-ideal completion. -/
theorem mappedIdealCompletionLinearEquiv_smul
    (r : AdicCompletion I R) (x : AdicCompletion I S) :
    adicCompletionLinearEquivMap I S (r • x) =
      r • adicCompletionLinearEquivMap I S x := by
  rw [Algebra.smul_def]
  apply AdicCompletion.ext
  intro n
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (r.val n)
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [AdicCompletion.val_mul]
  change quotEquivMapPow I S n (r.val n • x.val n) =
    (AdicCompletion.completionMap (B := S) I r).val n * quotEquivMapPow I S n (x.val n)
  rw [AdicCompletion.val_completionMap I n r a ha.symm, ← ha, ← hb]
  let J : Ideal S := ((I.map (algebraMap R S)) ^ n : Ideal S) • (⊤ : Submodule S S)
  change Ideal.Quotient.mk J (a • b) =
    Ideal.Quotient.mk J (algebraMap R S a) * Ideal.Quotient.mk J b
  rw [Algebra.smul_def, map_mul]

@[simp]
theorem mappedIdealCompletionLinearEquiv_of
    (s : S) :
    adicCompletionLinearEquivMap I S (AdicCompletion.of I S s) =
      algebraMap S (AdicCompletion (I.map (algebraMap R S)) S) s := by
  apply AdicCompletion.ext
  intro n
  rfl

/-- The canonical algebra homomorphism from the base-changed algebra to the
mapped-ideal completion. -/
noncomputable def tensorProductToMappedIdealCompletionAlgHom
    :
    (AdicCompletion I R ⊗[R] S) →ₐ[AdicCompletion I R]
      AdicCompletion (I.map (algebraMap R S)) S := by
  exact (IsScalarTower.toAlgHom R S
    (AdicCompletion (I.map (algebraMap R S)) S)).liftEquiv
      R (AdicCompletion I R) S
        (AdicCompletion (I.map (algebraMap R S)) S)

@[simp]
theorem tensorProductToMappedIdealCompletionAlgHom_tmul
    (r : AdicCompletion I R) (s : S) :
    tensorProductToMappedIdealCompletionAlgHom I (r ⊗ₜ[R] s) =
      r • algebraMap S (AdicCompletion (I.map (algebraMap R S)) S) s :=
  rfl

theorem tensorProductToMappedIdealCompletionAlgHom_apply
    (z : (AdicCompletion I R ⊗[R] S)) :
    tensorProductToMappedIdealCompletionAlgHom I z =
      adicCompletionLinearEquivMap I S
        (AdicCompletion.ofTensorProduct I S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul r s =>
      simp only [tensorProductToMappedIdealCompletionAlgHom_tmul,
        AdicCompletion.ofTensorProduct_tmul, mappedIdealCompletionLinearEquiv_smul,
        mappedIdealCompletionLinearEquiv_of]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem tensorProductToMappedIdealCompletionAlgHom_bijective
    (h : Function.Bijective (AdicCompletion.ofTensorProduct I S)) :
    Function.Bijective (tensorProductToMappedIdealCompletionAlgHom (S := S) I) := by
  rw [show (⇑(tensorProductToMappedIdealCompletionAlgHom (S := S) I) :
      (AdicCompletion I R ⊗[R] S) →
        AdicCompletion (I.map (algebraMap R S)) S) =
      fun z ↦ adicCompletionLinearEquivMap I S
        (AdicCompletion.ofTensorProduct I S z) by
    funext z
    exact tensorProductToMappedIdealCompletionAlgHom_apply I z]
  exact (adicCompletionLinearEquivMap I S).bijective.comp h

/-- For a finite algebra over a Noetherian ring, base change to the completed
base is canonically the completion at the mapped ideal. -/
noncomputable def tensorProductMappedIdealCompletionAlgEquiv
    [IsNoetherianRing R] [Module.Finite R S] :
    (AdicCompletion I R ⊗[R] S) ≃ₐ[AdicCompletion I R]
      AdicCompletion (I.map (algebraMap R S)) S := by
  exact AlgEquiv.ofBijective (tensorProductToMappedIdealCompletionAlgHom I)
    (tensorProductToMappedIdealCompletionAlgHom_bijective I
      (AdicCompletion.bijective_ofTensorProduct I S))

@[simp]
theorem tensorProductMappedIdealCompletionAlgEquiv_apply
    [IsNoetherianRing R] [Module.Finite R S]
    (z : AdicCompletion I R ⊗[R] S) :
    tensorProductMappedIdealCompletionAlgEquiv I z =
      tensorProductToMappedIdealCompletionAlgHom I z :=
  rfl

/-- For a finite free module, the canonical tensor-to-completion map is
bijective without any universe restriction on the module. -/
theorem ofTensorProduct_bijective_of_finite_free
    [Module.Free R S] [Module.Finite R S] :
    Function.Bijective (AdicCompletion.ofTensorProduct I S) := by
  let l := TensorProduct.lid R S
  have h : ⇑(AdicCompletion.ofTensorProduct I S) =
      (AdicCompletion.congr I l) ∘ adicCompletionTensorMap I R S := by
    funext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, Function.comp_apply]
    | tmul r s =>
      rw [Function.comp_apply, AdicCompletion.ofTensorProduct_tmul, adicCompletionTensorMap_tmul]
      have hone : AdicCompletion.of I R 1 = 1 :=
        map_one (algebraMap R (AdicCompletion I R))
      have hr : r = r • AdicCompletion.of I R 1 := by rw [hone, smul_eq_mul, mul_one]
      conv_rhs => rw [hr]
      rw [map_smul, AdicCompletion.map_of, map_smul, AdicCompletion.congr_apply,
        AdicCompletion.map_of]
      change r • AdicCompletion.of I S s =
        r • AdicCompletion.of I S ((TensorProduct.lid R S) (1 ⊗ₜ[R] s))
      rw [TensorProduct.lid_tmul, one_smul]
  rw [h]
  exact (AdicCompletion.congr I l).bijective.comp
    (adicCompletionTensorMap_bijective_of_finite_free I R S)

/-- For a finite free algebra, completed base change is canonically the
completion at the mapped ideal, with no equality constraint on the universes
of the two rings. -/
noncomputable def tensorProductMappedIdealCompletionFreeAlgEquiv
    [Module.Free R S] [Module.Finite R S] :
    (AdicCompletion I R ⊗[R] S) ≃ₐ[AdicCompletion I R]
      AdicCompletion (I.map (algebraMap R S)) S := by
  exact AlgEquiv.ofBijective
    (tensorProductToMappedIdealCompletionAlgHom I)
    (tensorProductToMappedIdealCompletionAlgHom_bijective I
      (ofTensorProduct_bijective_of_finite_free I))

@[simp]
theorem tensorProductMappedIdealCompletionFreeAlgEquiv_apply
    [Module.Free R S] [Module.Finite R S]
    (z : AdicCompletion I R ⊗[R] S) :
    tensorProductMappedIdealCompletionFreeAlgEquiv I z =
      tensorProductToMappedIdealCompletionAlgHom I z :=
  rfl

end EtaleFundamentalGroups

end
