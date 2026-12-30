/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Reduction to constant representatives in a valuation ring -/

@[expose] public section

namespace ValuationSubring

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
  (A : ValuationSubring E) (hKA : ∀ k : K, algebraMap K E k ∈ A)
  (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)

/-- The constants identify the residue field when each class has a constant representative. -/
noncomputable def constantResidueEquiv : K ≃+* IsLocalRing.ResidueField A := by
  let f : K →+* IsLocalRing.ResidueField A :=
    (IsLocalRing.residue A).comp ((algebraMap K E).codRestrict A hKA)
  refine RingEquiv.ofBijective f ⟨f.injective, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨k, hk⟩ := hArat a a.property
  refine ⟨k, ?_⟩
  change IsLocalRing.residue A (⟨algebraMap K E k, hKA k⟩ : A) = IsLocalRing.residue A a
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
  exact hk

/-- Reduce in the actual residue field and transport the result back to the constant field. -/
noncomputable def constantResidueRetraction : A →+* K :=
  (A.constantResidueEquiv hKA hArat).symm.toRingHom.comp (IsLocalRing.residue A)

/-- Reduction equals a constant exactly when their difference has valuation less than one. -/
theorem constantResidueRetraction_eq_iff (a : A) (k : K) :
    A.constantResidueRetraction hKA hArat a = k ↔
      A.valuation ((a : E) - algebraMap K E k) < 1 := by
  change (A.constantResidueEquiv hKA hArat).symm (IsLocalRing.residue A a) = k ↔ _
  rw [RingEquiv.symm_apply_eq]
  change IsLocalRing.residue A a = IsLocalRing.residue A (⟨algebraMap K E k, hKA k⟩ : A) ↔ _
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]; rfl

/-- The reduction is a representative of the residue class of the original element. -/
theorem constantResidueRetraction_spec (a : A) :
    A.valuation ((a : E) - algebraMap K E (A.constantResidueRetraction hKA hArat a)) < 1 :=
  (A.constantResidueRetraction_eq_iff hKA hArat a _).mp rfl

/-- The reduction sends the actual embedded constants to themselves. -/
theorem constantResidueRetraction_algebraMap (k : K) :
    A.constantResidueRetraction hKA hArat ⟨algebraMap K E k, hKA k⟩ = k :=
  (A.constantResidueEquiv hKA hArat).symm_apply_apply k

/-- Reduction to the constant field has the same kernel as the residue map. -/
theorem ker_constantResidueRetraction :
    RingHom.ker (A.constantResidueRetraction hKA hArat) = IsLocalRing.maximalIdeal A := by
  ext a
  rw [RingHom.mem_ker, A.constantResidueRetraction_eq_iff hKA hArat, map_zero, sub_zero]
  exact (A.valuation_lt_one_iff a).symm

end ValuationSubring
