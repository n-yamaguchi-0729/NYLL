/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Nakayama

/-!
# Perfect pairings detected over the residue field
-/

@[expose] public section

open scoped TensorProduct

universe u v w₁ w₂ w₁' w₂'

private theorem pairing_surjective_of_residue_surjective
    {R k M N Mk Nk : Type*} [CommRing R] [IsLocalRing R] [Field k] [Algebra R k]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Mk] [Module k Mk] [AddCommGroup Nk] [Module k Nk]
    [Module.Free R N] [Module.Finite R N]
    (hπ : Function.Surjective (algebraMap R k))
    (B : M →ₗ[R] N →ₗ[R] R) (Bk : Mk →ₗ[k] Nk →ₗ[k] k)
    (eM : k ⊗[R] M ≃ₗ[k] Mk) (eN : k ⊗[R] N ≃ₗ[k] Nk)
    (hcomp : ∀ m n, Bk (eM (1 ⊗ₜ[R] m)) (eN (1 ⊗ₜ[R] n)) = algebraMap R k (B m n))
    (hBk : Function.Surjective Bk) : Function.Surjective B := by
  let : Module R Nk := Module.compHom Nk (algebraMap R k)
  let : IsScalarTower R k Nk := IsScalarTower.of_compHom R k Nk
  let j : N →ₗ[R] Nk := eN.toLinearMap.restrictScalars R ∘ₗ TensorProduct.mk R k N 1
  have hN : IsBaseChange k j := IsBaseChange.of_equiv eN fun _ ↦ rfl
  let d := hN.toDualBaseChange
  have hpair : d.toLinearMap ∘ₗ B.baseChange k = Bk ∘ₗ eM.toLinearMap := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro a m
    change d (B.baseChange k (a ⊗ₜ[R] m)) = Bk (eM (a ⊗ₜ[R] m))
    apply hN.algHom_ext
    intro n
    change hN.toDualBaseChange (B.baseChange k (a ⊗ₜ[R] m)) (j n) =
      Bk (eM (a ⊗ₜ[R] m)) (eN (1 ⊗ₜ[R] n))
    rw [LinearMap.baseChange_tmul, hN.toDualBaseChange_tmul]
    have ha : a ⊗ₜ[R] m = a • ((1 : k) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul, LinearMap.smul_apply, hcomp, smul_eq_mul]
  have hbase : Function.Surjective (B.baseChange k) := by
    intro y
    obtain ⟨x, hx⟩ := (hBk.comp eM.surjective) (d y)
    exact ⟨x, d.injective ((LinearMap.congr_fun hpair x).trans hx)⟩
  let J := RingHom.ker (algebraMap R k)
  have hJ : J = IsLocalRing.maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (algebraMap R k) hπ)
  let D := Module.Dual R N
  let q := (J • (⊤ : Submodule R D)).mkQ
  let eJ : (R ⧸ J) ≃ₐ[R] k :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R k) hπ
  let e : k ⊗[R] D ≃ₗ[R] D ⧸ J • (⊤ : Submodule R D) :=
    eJ.symm.toLinearEquiv.rTensor D ≪≫ₗ TensorProduct.quotTensorEquivQuotSMul D J
  apply LinearMap.surjective_of_surjective_comp_mkQ B J
    (le_of_eq (hJ.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).symm))
  have hs := (e.surjective.comp hbase).comp (TensorProduct.mk_surjective R M k hπ)
  convert hs using 1
  funext m
  change q (B m) = e (B.baseChange k (1 ⊗ₜ[R] m))
  rw [LinearMap.baseChange_tmul]
  change q (B m) = TensorProduct.quotTensorEquivQuotSMul D J (eJ.symm 1 ⊗ₜ[R] B m)
  rw [map_one, TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul]
  rfl

/-- A bilinear pairing between finite free modules over a local ring is perfect when its
reduction to the residue field is perfect. -/
theorem LinearMap.bijective_and_flip_bijective_of_baseChange_residueField
    {R : Type u} [CommRing R] [IsLocalRing R] {k : Type v} [Field k] [Algebra R k]
    {M : Type w₁} {N : Type w₂} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {Mk : Type w₁'} {Nk : Type w₂'} [AddCommGroup Mk] [Module k Mk] [AddCommGroup Nk] [Module k Nk]
    [Module.Free R M] [Module.Finite R M] [Module.Free R N] [Module.Finite R N]
    (hπ : Function.Surjective (algebraMap R k))
    (B : M →ₗ[R] N →ₗ[R] R) (Bk : Mk →ₗ[k] Nk →ₗ[k] k)
    (eM : k ⊗[R] M ≃ₗ[k] Mk) (eN : k ⊗[R] N ≃ₗ[k] Nk)
    (hcomp : ∀ m n, Bk (eM (1 ⊗ₜ[R] m)) (eN (1 ⊗ₜ[R] n)) = algebraMap R k (B m n))
    (hBk : Function.Bijective Bk ∧ Function.Bijective Bk.flip) :
    Function.Bijective B ∧ Function.Bijective B.flip := by
  have hsurj : Function.Surjective B :=
    pairing_surjective_of_residue_surjective hπ B Bk eM eN hcomp hBk.1.surjective
  have hflip : Function.Surjective B.flip :=
    pairing_surjective_of_residue_surjective hπ B.flip Bk.flip eN eM
      (fun n m => hcomp m n) hBk.2.surjective
  have hbij : Function.Bijective B := by
    refine ⟨?_, hsurj⟩
    intro m m' h
    apply (Module.evalEquiv R M).injective
    apply LinearMap.ext
    intro φ
    obtain ⟨n, rfl⟩ := hflip φ
    exact LinearMap.congr_fun h n
  exact ⟨hbij, (LinearMap.IsPerfPair.of_bijective B hbij).bijective_right⟩
