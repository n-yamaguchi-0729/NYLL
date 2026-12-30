/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The residue degree of the original local valuation -/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open scoped ValuativeRel

universe u

/-- The residue field of the original local valuation has size `p ^ f`
for a positive integer `f`, using its given extension of the p-adic valuation. -/
theorem exists_padicIntegerRing_residueDegree
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)] :
    ∃ f : ℕ, 0 < f ∧ Nat.card (IsLocalRing.ResidueField 𝒪[K]) = p ^ f := by
  let : Fintype (IsLocalRing.ResidueField 𝒪[K]) := Fintype.ofFinite _
  have : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  obtain ⟨f, _, hCard⟩ := FiniteField.card (IsLocalRing.ResidueField 𝒪[K]) p
  exact ⟨(f : ℕ), f.pos, Nat.card_eq_fintype_card.trans hCard⟩

end JannsenWingberg
