/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic

public import Nyll.ValuedFieldTheory.Valuation.Completion.LaurentBaseChange
public import Mathlib.RingTheory.LinearDisjoint
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Scalar extension inside Laurent series -/

open scoped TensorProduct

attribute [local instance 2000] Algebra.toModule Algebra.toSMul

private theorem laurentConstant (A K : Type*) [CommRing A] [Field K] [Algebra A K] (a : A) :
    algebraMap A (LaurentSeries K) a = HahnSeries.C (algebraMap A K a) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

/-- A basis of constants remains independent over the Laurent field.
Testing a relation at each exponent recovers a relation over the base. -/
private theorem laurentDomain (K L : Type*) [Field K] [Field L] [Algebra K L] :
    IsDomain (LaurentSeries K ⊗[K] L) := by
  let f := ModularCurve.coeffMap (algebraMap K L)
  let : Algebra (LaurentSeries K) (LaurentSeries L) := f.toAlgebra
  have : IsScalarTower K (LaurentSeries K) (LaurentSeries L) := by
    refine IsScalarTower.of_algebraMap_eq (R := K) (S := LaurentSeries K)
      (A := LaurentSeries L) fun c => ?_
    change algebraMap K (LaurentSeries L) c = ModularCurve.coeffMap (algebraMap K L)
      (algebraMap K (LaurentSeries K) c)
    rw [laurentConstant, ModularCurve.algebraMap_laurentSeries_eq_single,
      ModularCurve.coeffMap_single, HahnSeries.C_apply]
  let constants : L →ₐ[K] LaurentSeries L :=
    { (HahnSeries.C : L →+* LaurentSeries L) with
      commutes' := fun c => (laurentConstant K L c).symm }
  let e := AlgHom.liftEquiv K (LaurentSeries K) L (LaurentSeries L) constants
  let b := Module.Free.chooseBasis K L
  have ind : LinearIndependent (LaurentSeries K)
      (e.toLinearMap ∘ b.baseChange (LaurentSeries K)) := by
    rw [linearIndependent_iff']
    intro t r h i hi
    simp only [Function.comp_apply, Module.Basis.baseChange_apply, AlgHom.toLinearMap_apply,
      e, AlgHom.liftEquiv_tmul, one_smul] at h
    refine HahnSeries.ext (funext fun n => ?_)
    change (r i).coeff n = 0
    refine linearIndependent_iff'.mp b.linearIndependent t (fun j => (r j).coeff n) ?_ i hi
    have hn := congrArg (fun y : LaurentSeries L => y.coeff n) h
    change (∑ j ∈ t, r j • constants (b j)).coeff n = 0 at hn
    rw [HahnSeries.coeff_sum] at hn
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hn
    change (r j).coeff n • b j = (f (r j) * HahnSeries.C (b j)).coeff n
    rw [mul_comm, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm]
    exact Algebra.smul_def _ _
  have inj : Function.Injective e.toLinearMap :=
    LinearMap.injective_of_linearIndependent (b.baseChange (LaurentSeries K)).span_eq ind
  exact Function.Injective.isDomain e.toRingHom inj

public theorem IntermediateField.isDomain_tensorProduct_of_le_laurentSeries
    (κ : Type*) [Field κ] (k : Type*) [Field k] [Algebra κ k]
    (R : IntermediateField κ (LaurentSeries κ)) :
    IsDomain (↥R ⊗[κ] k) := by
  have := laurentDomain κ k
  have : IsScalarTower κ κ (LaurentSeries κ) := IsScalarTower.of_algebraMap_eq
    (R := κ) (S := κ) (A := LaurentSeries κ) fun _ => rfl
  let m := Algebra.TensorProduct.map (R := κ) R.val (AlgHom.id κ k)
  have inj : Function.Injective m :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := k) R.val.toLinearMap
      Subtype.val_injective
  exact inj.isDomain m.toRingHom

public theorem IsDomain.tensorProduct_of_injective_algHom_laurentSeries
    (A : Type*) [CommRing A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (D : Type*) [CommRing D] [Nontrivial D] [Algebra A D]
    (φ : D →ₐ[A] LaurentSeries K) (hφ : Function.Injective φ)
    (L : Type*) [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] :
    IsDomain (L ⊗[A] D) := by
  have : IsScalarTower A K (LaurentSeries K) := by
    refine IsScalarTower.of_algebraMap_eq (R := A) (S := K) (A := LaurentSeries K) fun a => ?_
    rw [laurentConstant A K, laurentConstant K K, Algebra.algebraMap_self_apply]
  have : Module.Flat A K := IsLocalization.flat K (nonZeroDivisors A)
  have : Module.Flat A L := Module.Flat.trans A K L
  have := laurentDomain K L
  let swap := Algebra.TensorProduct.comm K L (LaurentSeries K)
  let loc := IsLocalization.algebraTensorEquiv (nonZeroDivisors A) K L (LaurentSeries K)
  let e := loc.symm.trans swap
  have : IsDomain (L ⊗[A] LaurentSeries K) := e.injective.isDomain e.toRingHom
  let m := Algebra.TensorProduct.lTensor (S := L) L φ
  have inj : Function.Injective m :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) φ.toLinearMap hφ
  exact inj.isDomain m.toRingHom
