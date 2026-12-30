/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.TensorProduct.Finite
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
import Mathlib.Algebra.Exact.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import StacksFrontier.Algebra.Module.FlatComplexBaseChange

/-!
# Projective kernels after localization of a bounded flat complex
-/

@[expose] public section

universe u

open TensorProduct

/-- A bounded flat complex that is exact in positive degrees after inverting `g` has a
finite projective initial kernel after any scalar extension in which `g` is a unit.
The scalar extension preserves exactness in positive degrees and commutes with this kernel. -/
theorem Module.Flat.projective_ker_baseChange_of_isLocalizationAway_of_ker_baseChange_le_range
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (g : R) (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away g S]
    (hex : ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange S) ≤ LinearMap.range ((d i).baseChange S))
    (A : Type u) [CommRing A] [Algebra R A] (hA : IsUnit (algebraMap R A g)) :
    Module.Finite A (LinearMap.ker ((d 0).baseChange A)) ∧
      Module.Projective A (LinearMap.ker ((d 0).baseChange A)) ∧
      (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A)) ∧
      Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A) := by
  let : Module.Flat R S := IsLocalization.flat S (Submonoid.powers g)
  let : Algebra S A := (IsLocalization.Away.lift g (g := algebraMap R A) hA).toAlgebra
  have : IsScalarTower R S A :=
    IsScalarTower.of_algebraMap_eq' (IsLocalization.Away.lift_comp g hA).symm
  let dS (i : ℕ) := (d i).baseChange S
  have exactS (i : ℕ) : Function.Exact (dS i) (dS (i + 1)) := by
    refine LinearMap.exact_of_comp_eq_zero_of_ker_le_range ?_ (hex i)
    change (d (i + 1)).baseChange S ∘ₗ (d i).baseChange S = 0
    rw [← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]
  have boundedS (i : ℕ) (hi : n < i) : Subsingleton (S ⊗[R] C i) := by
    have := hbd i hi.le
    infer_instance
  obtain ⟨flatKernel, universal⟩ :=
    StacksDraft.FlatComplex.universallyExact.{u, u, u} dS n boundedS 0 (fun i _ => exactS i)
  obtain ⟨exactAS, injectiveKernel, rangeKernel⟩ := universal A
  have bijectiveAS : Function.Bijective (TwoChartCech.kerBaseChangeHom (dS 0) A) := by
    constructor
    · intro x y h
      exact injectiveKernel (congrArg Subtype.val h)
    · intro y
      have hy : (y : A ⊗[S] (S ⊗[R] C 0)) ∈ LinearMap.ker ((dS 0).lTensor A) := y.property
      rw [← rangeKernel] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
  have bijectiveA := TwoChartCech.kerBaseChangeHom_bijective_of_flat_stage (d 0) S A bijectiveAS
  have exactA (i : ℕ) : Function.Exact ((d i).baseChange A) ((d (i + 1)).baseChange A) := by
    have h : Function.Exact (((d i).baseChange S).baseChange A)
        (((d (i + 1)).baseChange S).baseChange A) := exactAS i i.zero_le
    rwa [LinearMap.baseChange_baseChange, LinearMap.baseChange_baseChange, ← LinearMap.comp_assoc,
      LinearEquiv.precomp_exact_iff_exact, LinearEquiv.postcomp_exact_iff_exact,
      LinearEquiv.conj_symm_exact_iff_exact] at h
  let eS := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) S)
    (TwoChartCech.kerBaseChangeHom_bijective_of_flat (d 0) S)
  let eA := LinearEquiv.ofBijective (TwoChartCech.kerBaseChangeHom (d 0) A) bijectiveA
  let eSource := ((eS.baseChange S A _ _).symm).trans
    (AlgebraTensorModule.cancelBaseChange R S A A (LinearMap.ker (d 0)))
  let _ := hfin0
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers g) S inferInstance
  have : Module.Flat S (LinearMap.ker (dS 0)) := flatKernel
  have : Module.Finite S (LinearMap.ker (dS 0)) := Module.Finite.equiv eS
  have : Module.FinitePresentation S (LinearMap.ker (dS 0)) :=
    Module.finitePresentation_of_finite S ↥(LinearMap.ker (dS 0))
  have : Module.Projective S (LinearMap.ker (dS 0)) :=
    Module.Flat.projective_of_finitePresentation (R := S) (M := ↥(LinearMap.ker (dS 0)))
  have : Module.Projective A (A ⊗[S] LinearMap.ker (dS 0)) := Module.Projective.tensorProduct
  exact ⟨Module.Finite.equiv eA, Module.Projective.of_equiv (eSource.trans eA),
    fun i => (LinearMap.exact_iff.mp (exactA i)).le, bijectiveA⟩
