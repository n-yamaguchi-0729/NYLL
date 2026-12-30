/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Tensor
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.RingTheory.FaithfullyFlatFractionUnit
import StacksFrontier.RingTheory.RegularLocalRing.Basic
import StacksFrontier.RingTheory.RegularLocalRing.Criteria

import Mathlib.Algebra.Divisibility.Units

/-! # Reduced base change through a finite locally principal overring -/

public section

open IsLocalRing TensorProduct

private theorem reducedAtExtendedMaximal
    {D T : Type*} [CommRing D] [IsDomain D] [CommRing T] [IsNoetherianRing T]
    [Algebra D T] [Module.Flat D T] (Q : Ideal T) [Q.IsMaximal]
    (n : Ideal D) (hn : n = Q.under D) (he : n.map (algebraMap D T) = Q)
    (t : D) (ht : t ∈ n)
    (gen : ∀ x ∈ n, ∃ s ∉ n, ∃ y : D, s * x = t * y) :
    IsReduced (Localization.AtPrime Q) := by
  let L := Localization.AtPrime Q
  have : IsNoetherianRing L := IsLocalization.isNoetherianRing Q.primeCompl L inferInstance
  have : Module.Flat T L := IsLocalization.flat L Q.primeCompl
  have : Module.Flat D L := Module.Flat.trans D T L
  have ext : n.map (algebraMap D L) = maximalIdeal L := by
    rw [IsScalarTower.algebraMap_eq D T L, ← Ideal.map_map, he,
      IsLocalization.AtPrime.map_eq_maximalIdeal]
  have principal : maximalIdeal L = Ideal.span {algebraMap D L t} := by
    rw [← ext]
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_)
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ ht))
    intro x hx
    obtain ⟨s, hs, y, eq⟩ := gen x hx
    rw [hn] at hs
    have unit : IsUnit (algebraMap D L s) := by
      rw [IsScalarTower.algebraMap_apply D T L]
      exact IsLocalization.map_units L (⟨algebraMap D T s, hs⟩ : Q.primeCompl)
    change algebraMap D L x ∈ Ideal.span {algebraMap D L t}
    apply Ideal.mem_span_singleton.mpr
    exact unit.dvd_mul_left.mp ⟨algebraMap D L y, by rw [← map_mul, eq, map_mul]⟩
  by_cases zero : t = 0
  · rw [zero, map_zero, Ideal.span_singleton_zero] at principal
    let : Field L := (isField_iff_maximalIdeal_eq.mpr principal).toField
    exact inferInstanceAs (IsReduced L)
  have reg : algebraMap D L t ∈ nonZeroDivisors L :=
    mem_nonZeroDivisors_algebraMap_of_flat (D := L) (mem_nonZeroDivisors_of_ne_zero zero)
  have : IsRegularLocalRing L := by
    apply isRegularLocalRing_of_nonZeroDivisor L _ reg
    rw [← principal]
    exact inferInstanceAs (IsRegularLocalRing (ResidueField L))
  have : IsDomain L := IsRegularLocalRing.isDomain L
  exact inferInstanceAs (IsReduced L)

/-- Modulo the extension of its contraction to the right factor, every maximal
ideal vanishes. The residue hypothesis supplies the required representatives. -/
private theorem tensorMaximalExtension
    {A B D : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [CommRing D] [Algebra A D] [Module.Finite A D]
    (hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ maximalIdeal B)
    (Q : Ideal (B ⊗[A] D)) [Q.IsMaximal] :
    ∃ n : Ideal D, n.IsMaximal ∧
      n = Q.comap (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := D)).toRingHom ∧
      n.map (Algebra.TensorProduct.includeRight (R := A) (A := B) (B := D)).toRingHom = Q := by
  let T := B ⊗[A] D
  let i : D →ₐ[A] T := Algebra.TensorProduct.includeRight
  let n := Q.comap i.toRingHom
  let J := n.map i.toRingHom
  have : Algebra.IsIntegral B T := Algebra.IsIntegral.of_finite B T
  have : Algebra.IsIntegral A D := Algebra.IsIntegral.of_finite A D
  have qb : Q.under B = maximalIdeal B :=
    eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q)
  have small : (maximalIdeal A).map (algebraMap A D) ≤ n := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change i (algebraMap A D a) ∈ Q
    rw [i.commutes, IsScalarTower.algebraMap_apply A B T]
    change algebraMap A B a ∈ Q.under B
    rw [qb, ← hmax]
    exact Ideal.mem_map_of_mem _ ha
  have : n.IsPrime := Ideal.comap_isPrime Q i.toRingHom
  have mn : n.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
    have under : maximalIdeal A = n.under A :=
      (maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.ne_top inferInstance)
        (Ideal.map_le_iff_le_comap.mp small)
    rw [← under]
    infer_instance
  refine ⟨n, mn, rfl, le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_⟩
  have source : (maximalIdeal B).map (algebraMap B T) ≤ J := by
    rw [← hmax, Ideal.map_map, ← IsScalarTower.algebraMap_eq A B T]
    have step := Ideal.map_mono (f := i.toRingHom) small
    rw [Ideal.map_map, show i.toRingHom.comp (algebraMap A D) = algebraMap A T from
      RingHom.ext i.commutes] at step
    exact step
  let π := Ideal.Quotient.mk J
  have representatives (x : T) : ∃ d : D, π (i d) = π x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨d, hd⟩ := hx
      obtain ⟨e, he⟩ := hy
      exact ⟨d + e, by rw [map_add, map_add, hd, he, map_add]⟩
    | tmul b d =>
      obtain ⟨a, ha⟩ := hres b
      have agree : π (algebraMap B T b) = π (algebraMap A T a) := by
        change Ideal.Quotient.mk J (algebraMap B T b) = Ideal.Quotient.mk J (algebraMap A T a)
        apply Ideal.Quotient.eq.mpr
        rw [IsScalarTower.algebraMap_apply A B T, ← map_sub]
        exact source (Ideal.mem_map_of_mem _ ha)
      refine ⟨algebraMap A D a * d, ?_⟩
      rw [map_mul, i.commutes, map_mul, ← agree, ← map_mul]
      change π ((b ⊗ₜ[A] (1 : D)) * ((1 : B) ⊗ₜ[A] d)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  intro x hx
  obtain ⟨d, hd⟩ := representatives x
  have diff : i d - x ∈ J := Ideal.Quotient.eq.mp hd
  have sub : J ≤ Q := Ideal.map_le_iff_le_comap.mpr le_rfl
  have member : d ∈ n := by
    change i d ∈ Q
    simpa only [sub_add_cancel] using Q.add_mem (sub diff) hx
  have im : i d ∈ J := Ideal.mem_map_of_mem i.toRingHom member
  simpa only [sub_sub_cancel] using J.sub_mem im diff

theorem IsLocalRing.isReduced_quotient_map_of_flat_of_locallyPrincipalOverring
    {A B D₁ : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    [Algebra A B] [Module.Flat A B]
    (hmax : (IsLocalRing.maximalIdeal A).map (algebraMap A B) = IsLocalRing.maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - algebraMap A B a ∈ IsLocalRing.maximalIdeal B)
    [CommRing D₁] [IsDomain D₁] [Algebra A D₁] [Module.Finite A D₁]
    (hloc : ∀ 𝔫 : Ideal D₁, 𝔫.IsMaximal → ∃ t ∈ 𝔫, ∀ x ∈ 𝔫, ∃ s ∉ 𝔫, ∃ y : D₁, s * x = t * y)
    (𝔭 : Ideal A) (hker : RingHom.ker (algebraMap A D₁) = 𝔭) :
    IsReduced (B ⧸ 𝔭.map (algebraMap A B)) := by
  let T := B ⊗[A] D₁
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing B T
  have : IsReduced T := by
    apply isReduced_ofLocalizationMaximal T
    intro Q hQ
    obtain ⟨n, hn, hc, he⟩ := tensorMaximalExtension hmax hres Q
    obtain ⟨t, ht, gen⟩ := hloc n hn
    let : Algebra D₁ T := Algebra.TensorProduct.rightAlgebra
    have : Module.Flat D₁ T :=
      Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight A D₁ B).toLinearEquiv.symm
    exact reducedAtExtendedMaximal Q n hc he t ht gen
  subst 𝔭
  let f := Algebra.ofId A D₁
  let j := Ideal.Quotient.liftₐ (RingHom.ker (algebraMap A D₁)) f
    (fun _ hx => RingHom.mem_ker.mp hx)
  have hj : Function.Injective j :=
    (Ideal.injective_lift_iff (I := RingHom.ker (algebraMap A D₁)) (f := f.toRingHom)
      (fun _ hx => RingHom.mem_ker.mp hx)).mpr rfl
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (RingHom.ker (algebraMap A D₁))
  let k := Algebra.TensorProduct.lTensor (S := B) B j
  have hk : Function.Injective k := by
    change Function.Injective (j.toLinearMap.lTensor B)
    exact Module.Flat.lTensor_preserves_injective_linearMap j.toLinearMap hj
  exact isReduced_of_injective (k.comp e.toAlgHom) (hk.comp e.injective)
