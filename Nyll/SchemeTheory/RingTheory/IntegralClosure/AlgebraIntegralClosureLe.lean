/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.Localization.NormTrace
public import StacksFrontier.RingTheory.Lattice.Distance
public import StacksFrontier.RingTheory.Trace.CokernelAnnihilation
public import StacksFrontier.RingTheory.Trace.Integral

import Mathlib.Tactic.Choose

/-!
# Integral closure of a spanning subalgebra with unit discriminant
-/

public section

open Matrix
open scoped nonZeroDivisors

/-- A spanning subalgebra with an integral basis of unit discriminant
contains the integral closure. -/
theorem Algebra.integralClosure_le_of_isUnit_discr_of_span_eq_top
    {R : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {A : Type*} [CommRing A] [Algebra K A] [Algebra R A] [IsScalarTower R K A] [FiniteDimensional K
      A]
    (S : Subalgebra R A) (hS : Submodule.span K (S : Set A) = ⊤)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S)
    (hdisc : IsUnit (Algebra.discr R b)) : integralClosure R A ≤ S := by
  classical
  intro x hx
  have : Module.Finite R S := Module.Finite.of_basis b
  have : Module.Free R S := Module.Free.of_basis b
  have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) A := by
    apply (isLocalizedModule_iff_isLocalization (S := R⁰) (A := S) (Aₛ := A)).mp
    exact (Submodule.isLocalizedModule_subtype_iff_span_eq_top K S.toSubmodule).mpr hS
  let bK := b.localizationLocalization K R⁰ A
  have hbK (i : ι) : bK i = algebraMap S A (b i) :=
    Module.Basis.localizationLocalization_apply K R⁰ A b i
  have htr (i : ι) : ∃ r : R, algebraMap R K r = Algebra.trace K A (x * bK i) := by
    apply IsIntegrallyClosed.isIntegral_iff.mp
    apply Algebra.isIntegral_trace_of_finiteDimensional
    rw [hbK]
    exact (show IsIntegral R x from hx).mul
      ((Algebra.IsIntegral.isIntegral (R := R) (b i)).map (IsScalarTower.toAlgHom R S A))
  choose t ht using htr
  let δ := (Stacks.Trace.pairingMatrix (Algebra.trace R S) b).det
  have hδ : IsUnit δ := hdisc
  obtain ⟨s, hs⟩ := Stacks.Trace.det_pairingMatrix_smul_mem_range (Algebra.trace R S) b
    ((↑hδ.unit⁻¹ : R) • t)
  have htrace : Stacks.Trace.traceVector (Algebra.trace R S) b s = t := by
    change Stacks.Trace.traceVector (Algebra.trace R S) b s = δ • ((↑hδ.unit⁻¹ : R) • t) at hs
    rwa [smul_smul, hδ.mul_val_inv, one_smul] at hs
  have hpair (i : ι) : Algebra.trace K A (x * bK i) =
      Algebra.trace K A (algebraMap S A s * bK i) := by
    rw [← ht i, hbK, ← map_mul, Algebra.trace_localization R R⁰, mul_comm s (b i)]
    exact congrArg (algebraMap R K) (congrFun htrace i).symm
  have hdet : IsUnit (Algebra.traceMatrix K bK).det := by
    rw [← Algebra.discr_def, Algebra.discr_localizationLocalization R R⁰ A b]
    exact hdisc.map (algebraMap R K)
  have hxs : x = algebraMap S A s := by
    apply bK.equivFun.injective
    apply Matrix.mulVec_injective_of_det_ne_zero hdet.ne_zero
    rw [Algebra.traceMatrix_of_basis_mulVec, Algebra.traceMatrix_of_basis_mulVec]
    exact funext hpair
  rw [hxs]
  exact s.property
