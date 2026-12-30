/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Int
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.Finite
public import StacksCore.Algebra.Module.LocalizedModule.Submodule
public import StacksFrontier.AlgebraicGeometry.Variety.DimensionOne.Semilocalization
public import StacksFrontier.RingTheory.Module.Projective.LocallyConstantRank

/-! # Independent families spanning after semilocalization -/

@[expose] public section

namespace Module

universe u v

open scoped TensorProduct

/-- A finite module of constant fibre dimension has a single independent family spanning after
inverting an element outside the prescribed maximal ideals. -/
theorem exists_forall_notMem_and_linearIndependent_and_smul_mem_span_of_finrank_baseChange_eq
    {A : Type u} [CommRing A] [IsDomain A] {P : Type v} [AddCommGroup P] [Module A P]
      [Module.Finite A P]
    (d : ℕ) (S : Finset (Ideal A)) (hS : ∀ 𝔭 ∈ S, 𝔭.IsMaximal) (hSne : S.Nonempty)
    (hrank : ∀ (K : Type u) [Field K] [Algebra A K], Module.finrank K (TensorProduct A K P) = d) :
    ∃ (f : A) (e : Fin d → P), (∀ 𝔭 ∈ S, f ∉ 𝔭) ∧ LinearIndependent A e ∧
      ∀ p : P, f • p ∈ Submodule.span A (Set.range e) := by
  classical
  let primes : Finset {q : Ideal A // q.IsPrime} :=
    S.attach.image fun q => ⟨q.val, (hS q.val q.property).isPrime⟩
  let T := Ideal.primeFamilyCompl primes
  let B := Localization T
  have notMem_of_denominator (t : T) {q : Ideal A} (hq : q ∈ S) : (t : A) ∉ q := by
    have h : ∀ p ∈ primes, (t : A) ∉ p.val := by
      simpa only [T, Ideal.primeFamilyCompl, Submonoid.mem_iInf, Ideal.mem_primeCompl_iff]
        using t.property
    exact h ⟨q, (hS q hq).isPrime⟩
      (Finset.mem_image_of_mem _ (Finset.mem_attach S ⟨q, hq⟩))
  have : Finite (MaximalSpectrum B) :=
    Ideal.finite_maximalSpectrum_localization_primeFamilyCompl primes
  have : Module.Projective A P := by
    apply (Module.projective_iff_isLocallyConstant_finrank_fiber A P).mpr
    have h :
        (fun q : PrimeSpectrum A => Module.finrank q.asIdeal.ResidueField (q.asIdeal.Fiber P)) =
          Function.const (PrimeSpectrum A) d :=
      funext fun q => hrank q.asIdeal.ResidueField
    rw [h]
    exact IsLocallyConstant.const d
  have : Module.Flat A P := Module.Flat.of_projective
  obtain ⟨b⟩ := Module.nonempty_basis_of_flat_of_finrank_eq B (B ⊗[A] P) d fun q => by
    let K := B ⧸ q.asIdeal
    have : q.asIdeal.IsMaximal := q.isMaximal
    let : Field K := Ideal.Quotient.field q.asIdeal
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange A B K K P).finrank_eq.trans (hrank K)
  let l : P →ₗ[A] B ⊗[A] P := TensorProduct.mk A B P 1
  obtain ⟨t, ht⟩ := IsLocalizedModule.exist_integer_multiples_of_finite T l (fun i => b i)
  have hlift (i : Fin d) : ∃ x : P, l x = algebraMap A B (t : A) • b i := by
    obtain ⟨x, hx⟩ := ht i
    exact ⟨x, hx.trans (IsScalarTower.algebraMap_smul B (t : A) (b i)).symm⟩
  choose e he using hlift
  let hu := IsLocalization.map_units B t
  let b' := b.unitsSMul fun _ => hu.unit
  have he' (i : Fin d) : l (e i) = b' i := by
    rw [he i, Module.Basis.unitsSMul_apply]
    change algebraMap A B (t : A) • b i = (hu.unit : B) • b i
    rw [hu.unit_spec]
  have hspan : Submodule.span B (l '' Set.range e) = ⊤ := by
    have himage : l '' Set.range e = Set.range b' := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext he')
    rw [himage, b'.span_eq]
  have hgen := (Submodule.span_image_eq_top_iff B T l (Set.range e)).mp hspan
  let U := Submodule.span A (Set.range e)
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := A) (M := P)
  choose tG htG using fun i : G => hgen (i : P)
  let f : T := ∏ i : G, tG i
  have hcleared : (⊤ : Submodule A P) ≤ U.comap (LinearMap.lsmul A P (f : A)) := by
    rw [← hG, Submodule.span_le]
    intro x hx
    let i : G := ⟨x, hx⟩
    have hf : (f : A) = ((∏ j ∈ Finset.univ.erase i, tG j : T) : A) * (tG i : A) := by
      change ((∏ j : G, tG j : T) : A) = _
      rw [← Finset.prod_erase_mul Finset.univ tG (Finset.mem_univ i), Submonoid.coe_mul]
    change (f : A) • x ∈ U
    rw [hf, mul_smul]
    exact U.smul_mem _ (htG i)
  have hT : T ≤ nonZeroDivisors A := by
    intro a ha
    obtain ⟨q, hq⟩ := hSne
    exact mem_nonZeroDivisors_iff_ne_zero.mpr fun hz =>
      notMem_of_denominator ⟨a, ha⟩ hq (hz ▸ q.zero_mem)
  refine ⟨f, e, fun q hq => notMem_of_denominator f hq, ?_, fun x => hcleared (Submodule.mem_top)⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc' : ∑ j, algebraMap A B (c j) • b' j = 0 := calc
    _ = l (∑ j, c j • e j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← he' j, IsScalarTower.algebraMap_smul, map_smul]
    _ = 0 := by rw [hc, map_zero]
  apply IsLocalization.injective B hT
  rw [map_zero]
  exact Fintype.linearIndependent_iff.mp b'.linearIndependent _ hc' i

end Module
