/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.ModuleIsDirectLimitLinearEquiv
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Data.Finset.Order
public import Mathlib.Order.Directed
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.DirectLimit
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ext

import Nyll.SchemeTheory.Descent.DirectLimitTail

/-! # Invertible modules at finite stages of a directed limit -/

@[expose] public section

open TensorProduct
open AlgebraicCurves.Foundations.Algebra.Proofs
open Module_IsDirectLimit_exists_linearEquiv_of_finitePresentation.S17LFP

universe u v w

theorem Module.IsDirectLimit.exists_invertible_linearEquiv_baseChange
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    {B₀ : Type u} [CommRing B₀]
    (B : ι → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra B₀ (B i)]
    (τ : ∀ i j, i ≤ j → B i →ₐ[B₀] B j) [DirectedSystem B (fun i j h => τ i j h)]
    (Bω : Type u) [CommRing Bω] [Algebra B₀ Bω] (g : ∀ i, B i →ₐ[B₀] Bω)
    (hg : ∀ i j (h : i ≤ j), (g j).comp (τ i j h) = g i)
    (hsurj : ∀ b : Bω, ∃ i x, g i x = b)
    (hzero : ∀ i (x : B i), g i x = 0 → ∃ (j : ι) (h : i ≤ j), τ i j h x = 0)
    (Y : Type w) [AddCommGroup Y] [Module Bω Y] [Module.Invertible Bω Y] :
    ∃ (i : ι) (L : Type u) (_ : AddCommGroup L) (_ : Module (B i) L),
      Module.Invertible (B i) L ∧
      Nonempty (letI := (g i).toRingHom.toAlgebra; TensorProduct (B i) Bω L ≃ₗ[Bω] Y) := by
  have : Module.FinitePresentation Bω Y := Module.finitePresentation_of_projective _ _
  obtain ⟨i, M, additive, scalar, presented, ⟨model⟩⟩ := obj B τ Bω g hg hsurj Y
  let : Algebra (B i) Bω := (g i).toRingHom.toAlgebra
  have : Module.Invertible Bω (Bω ⊗[B i] M) := Module.Invertible.congr model.symm
  let C (j : Set.Ici i) := B j.val
  let : ∀ j : Set.Ici i, Algebra (B i) (C j) :=
    fun j => (τ i j.val j.property).toRingHom.toAlgebra
  have : Nonempty (Set.Ici i) := ⟨⟨i, le_rfl⟩⟩
  obtain ⟨maps, legs, directed, system, agree, comm, cover, vanish⟩ :=
    Module.IsDirectLimit.rebase_tail B τ Bω g hg hsurj hzero i (fun _ => rfl)
  obtain ⟨j, line⟩ := inv_desc C maps Bω legs comm cover vanish M
  let : Algebra (B j.val) Bω := (g j.val).toRingHom.toAlgebra
  have : IsScalarTower (B i) (C j) Bω :=
    IsScalarTower.of_algebraMap_eq fun x =>
      ((legs j).commutes x).symm.trans (agree j _)
  refine ⟨j.val, C j ⊗[B i] M, inferInstance, inferInstance, line, ⟨?_⟩⟩
  exact TensorProduct.AlgebraTensorModule.cancelBaseChange (B i) (C j) Bω Bω M ≪≫ₗ model
