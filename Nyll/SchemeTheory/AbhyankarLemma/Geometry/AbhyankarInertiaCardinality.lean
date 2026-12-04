/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.AbhyankarLemma.Geometry.Basic

/-! # Abhyankar absorption preserves the auxiliary inertia order -/

@[expose] public section

noncomputable section

namespace TameAbhyankar.SGA1

attribute [local instance] EtaleFundamentalGroups.Inertia.normalizationInertiaImageAction

/-- In the actual compositum, divisibility of the two tame factors' orders
makes top inertia and the auxiliary contracted inertia have equal orders. -/
theorem normalizationInertia_card_eq_right_of_tame_absorption
    {V K E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Field E] [Algebra V K] [IsFractionRing V K]
    [Algebra K E] [Algebra V E] [IsScalarTower V K E]
    [FiniteDimensional K E] [IsGalois K E]
    (M N : IntermediateField K E) [Normal K M] [Normal K N]
    [Algebra V M] [IsScalarTower V K M] [IsScalarTower V M E]
    [Algebra V N] [IsScalarTower V K N] [IsScalarTower V N E]
    (hsup : M ⊔ N = ⊤)
    (hM : ∀ (Q : Ideal (integralClosure V E)), [Q.IsMaximal] →
      NormalizationInertia.IsTameAt M Q)
    (hN : ∀ (Q : Ideal (integralClosure V E)), [Q.IsMaximal] →
      NormalizationInertia.IsTameAt N Q)
    (hdiv : ∀ (Q : Ideal (integralClosure V E)), [Q.IsMaximal] →
      Nat.card ((normalizationLowerPrime (V := V) M Q).toAddSubgroup.inertia Gal(M/K)) ∣
        Nat.card ((normalizationLowerPrime (V := V) N Q).toAddSubgroup.inertia Gal(N/K)))
    (Q : Ideal (integralClosure V E)) [Q.IsMaximal] :
    Nat.card (Q.toAddSubgroup.inertia Gal(E/K)) =
      Nat.card ((normalizationLowerPrime (V := V) N Q).toAddSubgroup.inertia Gal(N/K)) := by
  let : IsDedekindDomain V := isDedekindDomain_of_isDiscreteValuationRing V
  let : Algebra.IsSeparable K N := Algebra.isSeparable_tower_bot_of_isSeparable (F := K) N E
  let : IsGalois K N := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  obtain ⟨_, _, hSurj, hKer, hRel, _⟩ :=
    abhyankar_for_all_maximalIdeals_of_dvr M N hsup hM hN hdiv Q
  let r := normalizationInertiaRestriction (V := V) N Q
  let j := idealRelativeInertiaInclusion (Q := Q) (normalizationRestrictionHom N)
  have hCard : Nat.card r.ker = 1 := by
    change r.ker = j.range at hKer
    rw [hKer]
    have hinj := idealRelativeInertiaInclusion_injective (Q := Q) (normalizationRestrictionHom N)
    exact (Nat.card_congr (Equiv.ofInjective j hinj)).symm.trans hRel
  exact (Subgroup.card_ker_mul_card_of_surjective (f := r) hSurj).symm.trans
    (by rw [hCard, one_mul])

end TameAbhyankar.SGA1
