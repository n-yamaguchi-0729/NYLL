/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameComparison
public import Nyll.JannsenWingberg.Arithmetic.LocalNormalization
public import Nyll.JannsenWingberg.Arithmetic.PadicDegreeFormula
public import Nyll.JannsenWingberg.Arithmetic.LocalTameMarking
public import Nyll.JannsenWingberg.Arithmetic.LocalTameDegree
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The marked full tame quotient of the original finite p-adic extension -/

public section

namespace JannsenWingberg

open SchemeTheory
open scoped ValuativeRel

universe u v

/-- The original finite extension has the full tame presentation for `p ^ f`,
where `f` is its original residue degree. The equivalence preserves the same
chosen Frobenius, inertia generator, and intrinsic unramified degree. -/
theorem exists_padicFiniteExtensionMarkedTameEquiv
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (Ω : Type v) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] Ω).carrier) [Q.IsMaximal] :
    let : IsLocalRing (normalizationCommAlgCat 𝒪[K] Ω).carrier :=
      localNormalization_isLocalRing K Ω
    let : Fintype 𝓀[K] := Fintype.ofFinite _
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    ∃ e : TamePresentation.Carrier (p ^ f) ≃ₜ* LocalTame.TameQuotient 𝒪[K] K Ω Q,
      e (TamePresentation.sigma (p ^ f)) = LocalTame.markedFrobenius 𝒪[K] K Ω Q ∧
      e (TamePresentation.tau (p ^ f)) = LocalTame.markedInertia 𝒪[K] K Ω Q ∧
      (LocalTame.degree 𝒪[K] K Ω Q).comp (ContinuousMonoidHom.ofClass e) =
        TamePresentation.degree (p ^ f) := by
  intro instLocal instFinite f
  have hCard : Fintype.card 𝓀[K] = p ^ f := by
    rw [← Nat.card_eq_fintype_card]
    exact (padicFiniteExtension_degree_formula p K).2.2.2
  have hRaw := LocalTame.exists_markedTameEquiv 𝒪[K] K Ω Q
  rw [← hCard]
  exact hRaw

end JannsenWingberg
