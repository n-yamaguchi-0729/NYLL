/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingEq

/-! # Separation of tensors by the dual basis on a closed fibre -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover
open scoped TensorProduct

private theorem zeroOfDualCoordinates {B k V A : Type u} [CommRing B] [Field k] [Algebra B k]
    [AddCommGroup V] [Module k V] [Module.Finite k V] [Module B V] [IsScalarTower B k V]
    [AddCommGroup A] [Module B A] (z : V ⊗[B] A)
    (zero : ∀ ξ : Module.Dual k V, (ξ.restrictScalars B).rTensor A z = 0) : z = 0 := by
  let b := Module.finBasis k V
  let project := fun j => ((b.dualBasis j).restrictScalars B).rTensor A
  let insert := fun j => ((LinearMap.toSpanSingleton k V (b j)).restrictScalars B).rTensor A
  have expand (x : V ⊗[B] A) : ∑ j, insert j (project j x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | tmul v a =>
      simp only [insert, project, LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply,
        LinearMap.toSpanSingleton_apply]
      rw [← TensorProduct.sum_tmul]
      simp only [b.dualBasis_apply, b.sum_repr]
  refine (expand z).symm.trans (Finset.sum_eq_zero fun j _ => ?_)
  exact (congrArg (insert j) (zero (b.dualBasis j))).trans (map_zero _)

theorem
  AlgebraicGeometry.SmallExtension.IsFibreReading.eq_zero_of_isFibreReading_zero_of_flat
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V] (ι : V →ₗ[B₁] B₁)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [Flat f]
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hW' : i ⁻¹ᵁ U ≤ W)
    (δ : Γ(X, U)) (hδ : IsFibreReading V ι f fk i U W hW δ 0) :
    δ = 0 := by
  obtain rfl := le_antisymm hW hW'
  let : Algebra B₁ Γ(X, U) := algebraOfHom f U
  let := algebraOfHom fk (i ⁻¹ᵁ U)
  obtain ⟨e, coordinates⟩ := readingCoordinates ι f fk i hi U hU _ le_rfl
  obtain ⟨z, total, read⟩ := coordinates δ 0 hδ
  have vanish : z = 0 := by
    apply zeroOfDualCoordinates (k := ResidueField B₁)
    intro ξ
    apply e.injective
    have eq := read ξ
    erw [LinearMap.zero_apply, OModulePresheaf.res_refl_apply] at eq
    exact eq.symm.trans (map_zero e).symm
  rw [← total, vanish, map_zero, map_zero]
