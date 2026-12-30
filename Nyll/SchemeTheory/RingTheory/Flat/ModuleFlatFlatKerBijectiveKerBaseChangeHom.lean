/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import StacksFrontier.Algebra.Homology.FlatComplexTopDegree

/-!
# Flat kernels and base change for bounded complexes
-/

@[expose] public section

universe u

open TensorProduct Stacks.FlatComplexTopDegree

/-- If a bounded complex of flat modules is exact in positive degrees, its initial
kernel is flat and commutes with base change. The base-changed complex remains exact
in positive degrees. -/
theorem Module.Flat.flat_ker_and_bijective_kerBaseChangeHom_of_forall_ker_le_range
    {R : Type u} [CommRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbd : ∀ i, n ≤ i → Subsingleton (C i))
    (hex : ∀ i : ℕ, LinearMap.ker (d (i + 1)) ≤ LinearMap.range (d i)) :
    Module.Flat R (LinearMap.ker (d 0)) ∧
      (∀ (A : Type u) [CommRing A] [Algebra R A],
        Function.Bijective (TwoChartCech.kerBaseChangeHom (d 0) A)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A] (i : ℕ),
        LinearMap.ker ((d (i + 1)).baseChange A) ≤ LinearMap.range ((d i).baseChange A) := by
  have hexact (i : ℕ) : Function.Exact (d i) (d (i + 1)) :=
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range (hdd i) (hex i)
  have : Module.Flat R (LinearMap.range (d 0)) :=
    flat_range d 0 n hbd (fun i _ => hexact i) 0 le_rfl
  have hflat := CochainComplex.KFlat.flat_ker_of_surjective (d 0).rangeRestrict
    (d 0).surjective_rangeRestrict
  rw [LinearMap.ker_rangeRestrict] at hflat
  have hrange (A : Type u) [CommRing A] [Algebra R A] (i : ℕ) :
      LinearMap.range ((LinearMap.ker (d i)).subtype.lTensor A) =
        LinearMap.ker ((d i).lTensor A) :=
    range_lTensor_ker_subtype d i n hbd (fun j _ => hexact j) A
  refine ⟨hflat, fun A _ _ => ⟨?_, ?_⟩, fun A _ _ i y hy => ?_⟩
  · intro x y hxy
    apply lTensor_ker_subtype_injective d 0 n hbd (fun i _ => hexact i) A
    exact congrArg Subtype.val hxy
  · intro y
    have hy : (y : A ⊗[R] C 0) ∈ LinearMap.ker ((d 0).lTensor A) :=
      LinearMap.mem_ker.mpr y.property
    rw [← hrange A 0] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  · have hy' : y ∈ LinearMap.ker ((d (i + 1)).lTensor A) :=
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hy)
    rw [← hrange A (i + 1), LinearMap.exact_iff.mp (hexact i)] at hy'
    have hcomp : ((LinearMap.range (d i)).subtype.lTensor A) ∘ₗ (d i).rangeRestrict.lTensor A =
        (d i).lTensor A := by
      rw [← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict]
    change y ∈ LinearMap.range ((d i).lTensor A)
    rw [← hcomp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
      (LinearMap.lTensor_surjective A (d i).surjective_rangeRestrict))]
    exact hy'
