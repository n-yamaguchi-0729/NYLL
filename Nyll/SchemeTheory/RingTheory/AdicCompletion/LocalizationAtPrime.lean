/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import StacksFrontier.RingTheory.AdicCompletion.IntersectionOfMaximalIdeals

/-!
# Adic completion commutes with localization at a maximal ideal

For a maximal ideal `Q` of a commutative ring `S`, localization at `Q`
induces the Stacks completion isomorphism. Its evaluation at each level is the
canonical map on the corresponding quotients by powers of the maximal ideals.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe uS

variable {S : Type uS} [CommRing S]

section AtPrime

variable (Q : Ideal S) [Q.IsMaximal]

local notation "S_Q" => Localization.AtPrime Q
local notation "m_Q" => IsLocalRing.maximalIdeal S_Q

/-- Completion at a maximal ideal is canonically equivalent to completion of its localization. -/
noncomputable def adicCompletionLocalizationAtPrimeRingEquiv :
    AdicCompletion Q S ≃+* AdicCompletion m_Q S_Q :=
  RingEquiv.ofBijective
    (adicCompletionMap (algebraMap S S_Q) Q m_Q
      (IsLocalization.AtPrime.map_eq_maximalIdeal Q S_Q).le)
    (Stacks.AdicCompletion.adicCompletionMap_bijective_of_map_eq (algebraMap S S_Q) Q m_Q
      (IsLocalization.AtPrime.map_eq_maximalIdeal Q S_Q)
      (Stacks.AdicCompletion.bijective_adicCompletionMap_localization_atPrime Q S_Q))

@[simp]
theorem evalₐ_adicCompletionLocalizationAtPrimeRingEquiv
    (n : ℕ) (x : AdicCompletion Q S) :
    AdicCompletion.evalₐ m_Q n
        (adicCompletionLocalizationAtPrimeRingEquiv Q x) =
      IsLocalization.AtPrime.equivQuotMaximalIdealPow Q S_Q n
        (AdicCompletion.evalₐ Q n x) := by
  change AdicCompletion.evalₐ m_Q n
      (adicCompletionMap (algebraMap S S_Q) Q m_Q
        (IsLocalization.AtPrime.map_eq_maximalIdeal Q S_Q).le x) = _
  rw [adicCompletionMap_evalₐ]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ Q n x)
  rw [← ha, Ideal.quotientMap_mk, IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk]

@[simp]
theorem evalₐ_adicCompletionLocalizationAtPrimeRingEquiv_symm
    (n : ℕ) (x : AdicCompletion m_Q S_Q) :
    AdicCompletion.evalₐ Q n
        ((adicCompletionLocalizationAtPrimeRingEquiv Q).symm x) =
      (IsLocalization.AtPrime.equivQuotMaximalIdealPow Q S_Q n).symm
        (AdicCompletion.evalₐ m_Q n x) := by
  apply (IsLocalization.AtPrime.equivQuotMaximalIdealPow Q S_Q n).injective
  rw [AlgEquiv.apply_symm_apply, ← evalₐ_adicCompletionLocalizationAtPrimeRingEquiv,
    RingEquiv.apply_symm_apply]

/-- The canonical algebra equivalence over `S`: completion at `Q` agrees with
completion of `Localization.AtPrime Q` at its maximal ideal. -/
noncomputable def adicCompletionLocalizationAtPrimeAlgEquiv :
    AdicCompletion Q S ≃ₐ[S] AdicCompletion m_Q S_Q :=
  AlgEquiv.ofCommutes
    (e := adicCompletionLocalizationAtPrimeRingEquiv Q) (fun x => by
      apply AdicCompletion.ext_evalₐ
      intro n
      simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        evalₐ_adicCompletionLocalizationAtPrimeRingEquiv, AdicCompletion.evalₐ_of,
        IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk, Ideal.Quotient.mk_algebraMap])

@[simp]
theorem evalₐ_adicCompletionLocalizationAtPrimeAlgEquiv
    (n : ℕ) (x : AdicCompletion Q S) :
    AdicCompletion.evalₐ m_Q n
        (adicCompletionLocalizationAtPrimeAlgEquiv Q x) =
      IsLocalization.AtPrime.equivQuotMaximalIdealPow Q S_Q n
        (AdicCompletion.evalₐ Q n x) :=
  evalₐ_adicCompletionLocalizationAtPrimeRingEquiv Q n x

end AtPrime

end EtaleFundamentalGroups

end
