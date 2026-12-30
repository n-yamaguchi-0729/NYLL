/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module

/-! # The torsion of a finite module over a valuation ring has a common annihilator -/

@[expose] public section

open Submodule

theorem ValuationRing.exists_ne_zero_forall_smul_eq_zero_of_module_finite
    {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ a : R, a ≠ 0 ∧ ∀ m : M, (∃ c : R, c ≠ 0 ∧ c • m = 0) → a • m = 0 := by
  let T := torsion R M
  have : Module.Flat R (M ⧸ T) :=
    (Module.Flat.flat_iff_torsion_eq_bot_of_isBezout).mpr Submodule.QuotientTorsion.torsion_eq_bot
  have : Module.Free R (M ⧸ T) := Module.free_of_flat_of_isLocalRing
  have : Module.Projective R (M ⧸ T) := Module.Projective.of_free
  have : Module.FinitePresentation R (M ⧸ T) := Module.finitePresentation_of_projective R _
  have hfg : T.FG := by
    rw [← T.ker_mkQ]
    exact Module.FinitePresentation.fg_ker T.mkQ T.mkQ_surjective
  classical
  have common (s : Finset M) (hs : (s : Set M) ⊆ T) :
      ∃ a : R, a ≠ 0 ∧ (s : Set M) ⊆ torsionBy R M a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, Finset.coe_empty ▸ Set.empty_subset _⟩
    | insert x s hx ih =>
      obtain ⟨a, ha, hsa⟩ := ih fun y hy ↦ hs (Finset.mem_insert_of_mem hy)
      have hxt : x ∈ T := hs (Finset.mem_insert_self x s)
      obtain ⟨b, hb⟩ := (mem_torsion_iff x).mp hxt
      refine ⟨a * b, mul_ne_zero ha (nonZeroDivisors.coe_ne_zero b), fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (mem_torsionBy_iff _ _).mpr (by rw [mul_smul, ← Submonoid.smul_def, hb, smul_zero])
      · exact (mem_torsionBy_iff _ _).mpr
          (by rw [mul_comm, mul_smul, (mem_torsionBy_iff _ _).mp (hsa hy), smul_zero])
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨a, ha, hsa⟩ := common s (hs ▸ subset_span)
  have hle : T ≤ torsionBy R M a := hs ▸ span_le.mpr hsa
  refine ⟨a, ha, fun m ⟨c, hc, hcm⟩ ↦ ?_⟩
  exact (mem_torsionBy_iff _ _).mp
    (hle ((mem_torsion_iff m).mpr ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc⟩, hcm⟩))
