/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.RingHomExtend
import Nyll.SchemeTheory.FunctionFields.AlgebraAlgHomApplyNeZero
import Mathlib.RingTheory.Ideal.Nonunits

/-! # Places over an algebraically closed field avoiding specified zeros -/

@[expose] public section

namespace IsAlgClosed

/-- Evaluate a finitely generated algebra away from the prescribed zero loci,
then extend this evaluation to a place of the ambient field. -/
theorem exists_valuationSubring_ringHom_retraction_forall_valuation_eq_one
    (K E : Type*) [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
    (S : Finset E) (hS : (0 : E) ∉ S) :
    ∃ (A : ValuationSubring E) (hK : ∀ c : K, algebraMap K E c ∈ A) (σ : A →+* K),
      RingHom.ker σ = IsLocalRing.maximalIdeal A ∧
      (∀ c : K, σ ⟨algebraMap K E c, hK c⟩ = c) ∧
      ∀ s ∈ S, A.valuation s = 1 := by
  let R := Algebra.adjoin K (S : Set E)
  have : Algebra.FiniteType K R := (Subalgebra.fg_iff_finiteType R).mp ⟨S, rfl⟩
  let g : S → R := fun s ↦ ⟨s.val, Algebra.subset_adjoin s.property⟩
  have nz (s : S) : g s ≠ 0 := by
    intro hz
    have heq : s.val = 0 := congrArg Subtype.val hz
    exact hS (heq ▸ s.property)
  obtain ⟨χ, hχ⟩ :=
    Algebra.exists_algHom_forall_apply_ne_zero_of_finiteType_of_isAlgClosed (k := K) g nz
  obtain ⟨B, hB, f, hf, ker⟩ :=
    ValuationSubring.exists_ringHom_extend_of_isAlgClosed R.toSubring χ.toRingHom
  let j := Subring.inclusion hB
  have eval (r : R) : f (j r) = χ r := DFunLike.congr_fun hf r
  refine ⟨B, fun c ↦ hB (R.algebraMap_mem c), f, ker, ?_, ?_⟩
  · exact fun c ↦ (eval (algebraMap K R c)).trans (χ.commutes c)
  · intro s hs
    let i : S := ⟨s, hs⟩
    apply (B.valuation_eq_one_iff (j (g i))).mp
    apply IsLocalRing.notMem_maximalIdeal.mp
    rw [← ker, RingHom.mem_ker, eval]
    exact hχ i

/-- A place fixing the coefficient field, without restrictions on its values. -/
theorem exists_valuationSubring_ringHom_retraction
    (K K' : Type*) [Field K] [IsAlgClosed K] [Field K'] [Algebra K K'] :
    ∃ (A : ValuationSubring K') (hK : ∀ c : K, algebraMap K K' c ∈ A) (σ : A →+* K),
      RingHom.ker σ = IsLocalRing.maximalIdeal A ∧
      ∀ c : K, σ ⟨algebraMap K K' c, hK c⟩ = c := by
  exact (exists_valuationSubring_ringHom_retraction_forall_valuation_eq_one K K' ∅
    (Finset.notMem_empty _)).imp fun B h ↦ h.imp fun hK e ↦
      e.imp fun _ hσ ↦ ⟨hσ.1, hσ.2.1⟩

end IsAlgClosed
