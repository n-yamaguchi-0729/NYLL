/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Nyll.SchemeTheory.HomologicalAlgebra.CochainModuleComparison
import StacksFrontier.Homology.Perfect.FiniteComplexEulerCharacteristic

/-! # The Euler characteristic of a finite cochain complex -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

/-- Stacks Tag 0BDJ applied to the extension by zero of a finite cochain complex. -/
theorem Module.finrank_add_alternatingSum_finrank_eq_of_finite_complex
    (k : Type u) [Field k]
    (K : ℕ → Type u) [∀ i, AddCommGroup (K i)] [∀ i, Module k (K i)] [∀ i, Module.Finite k (K i)]
    (δ : ∀ i, K i →ₗ[k] K (i + 1)) (hδδ : ∀ i, δ (i + 1) ∘ₗ δ i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (K i))
    (H0 : Type u) [AddCommGroup H0] [Module k H0] (e₀ : H0 ≃ₗ[k] LinearMap.ker (δ 0))
    (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module k (H i)]
    (π : ∀ i, LinearMap.ker (δ (i + 1)) →ₗ[k] H i) (hπ : ∀ i, Function.Surjective (π i))
    (hπker : ∀ i, LinearMap.ker (π i) =
      (LinearMap.range (δ i)).comap (LinearMap.ker (δ (i + 1))).subtype) :
    (Module.finrank k H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * (Module.finrank k (H i)
      : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (K i) : ℤ) := by
  classical
  let X (i : ℕ) : ModuleCat.{u} k := ModuleCat.of k (K i)
  let d (i : ℕ) : X i ⟶ X (i + 1) := ModuleCat.ofHom (δ i)
  let N := CochainComplex.of X d (fun i => ModuleCat.hom_ext (hδδ i))
  let E := ComplexShape.embeddingUpNat
  let C := N.extend E
  let indices := (Finset.range (n + 1)).map (Nat.castEmbedding : ℕ ↪ ℤ)
  have xIso (i : ℕ) : C.X (i : ℤ) ≅ X i := N.extendXIso E rfl
  have hneg (i : ℕ) : IsZero (C.X (Int.negSucc i)) :=
    N.isZero_extend_X E _ (fun j hj => by
      change (j : ℤ) = Int.negSucc i at hj
      omega)
  have hzero (i : ℤ) (hi : i ∉ indices) : IsZero (C.X i) := by
    cases i with
    | ofNat i =>
      have hn : ¬ i < n + 1 := fun h =>
        hi (Finset.mem_map.mpr ⟨i, Finset.mem_range.mpr h, rfl⟩)
      exact (xIso i).isZero_iff.mpr (ModuleCat.isZero_iff_subsingleton.mpr (hbdd i (by omega)))
    | negSucc i => exact hneg i
  have hfin (i : ℤ) : Module.Finite k (C.X i) := by
    cases i with
    | ofNat i => exact (xIso i).toLinearEquiv.symm.finiteDimensional
    | negSucc i =>
      have : Subsingleton (C.X (Int.negSucc i)) := ModuleCat.isZero_iff_subsingleton.mp (hneg i)
      exact Module.Finite.of_surjective (0 : k →ₗ[k] C.X (Int.negSucc i))
        (fun _ => ⟨0, Subsingleton.elim _ _⟩)
  have hsupp : {i : ℤ | ¬ IsZero (C.X i)}.Finite :=
    indices.finite_toSet.subset (fun i hi => by
      by_contra h
      exact hi (hzero i h))
  have hC : GradedObject.finrankSupport C.X ⊆ (indices : Set ℤ) :=
    (GradedObject.finrankSupport_subset_iff _ _).2 (fun i hi => by
      have : Subsingleton (C.X i) := ModuleCat.isZero_iff_subsingleton.mp (hzero i hi)
      exact Module.finrank_zero_of_subsingleton)
  have hCH : GradedObject.finrankSupport (fun i => C.homology i) ⊆ (indices : Set ℤ) :=
    (GradedObject.finrankSupport_subset_iff _ _).2 (fun i hi => by
      have hz := (C.sc i).isZero_homology_of_isZero_X₂ (hzero i hi)
      have : Subsingleton (C.homology i) := ModuleCat.isZero_iff_subsingleton.mp hz
      exact Module.finrank_zero_of_subsingleton)
  have hd (i : ℕ) : (N.d i (i + 1)).hom = δ i :=
    congrArg ModuleCat.Hom.hom (CochainComplex.of_d X d i)
  have hH (i : ℕ) : Module.finrank k (C.homology (i : ℤ)) =
      match i with
      | 0 => Module.finrank k H0
      | j + 1 => Module.finrank k (H j) := by
    rw [(N.extendHomologyIso E (j := i) (j' := (i : ℤ)) rfl).toLinearEquiv.finrank_eq]
    cases i with
    | zero =>
      rw [N.moduleCatHomologyZeroLinearEquiv.finrank_eq, hd 0]
      exact e₀.finrank_eq.symm
    | succ i =>
      rw [(N.moduleCatHomologySuccLinearEquiv i).finrank_eq, hd i, hd (i + 1), ← hπker i]
      exact (LinearMap.quotKerEquivOfSurjective (π i) (hπ i)).finrank_eq
  have hsign (i : ℕ) : ((ComplexShape.up ℤ).χ (i : ℤ) : ℤ) = (-1 : ℤ) ^ i :=
    Int.coe_negOnePow_natCast i
  have hX (i : ℕ) : Module.finrank k (C.X (i : ℤ)) = Module.finrank k (K i) :=
    (xIso i).toLinearEquiv.finrank_eq
  have hEuler : C.eulerChar =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank k (K i) : ℤ) := by
    rw [C.eulerChar_eq_sum_finSet_of_finrankSupport_subset indices hC]
    simp only [indices, Finset.sum_map, Nat.castEmbedding_apply, hsign]
    exact Finset.sum_congr rfl fun i _ => by rw [show Nat.castEmbedding i = (i : ℤ) from rfl, hX]
  have hHomologyEuler : C.homologyEulerChar =
      (Module.finrank k H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) *
        (Module.finrank k (H i) : ℤ) := by
    rw [C.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset indices hCH]
    simp only [indices, Finset.sum_map, Nat.castEmbedding_apply, hsign]
    rw [Finset.sum_range_succ']
    rw [add_comm]
    congr 1
    · rw [show Nat.castEmbedding 0 = ((0 : ℕ) : ℤ) from rfl, hH, pow_zero, one_mul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show Nat.castEmbedding (i + 1) = ((i + 1 : ℕ) : ℤ) from rfl, hH]
  exact hHomologyEuler.symm.trans
    ((StacksDraft.Perfect.homologyEulerChar_eq_eulerChar C hfin hsupp).trans hEuler)
