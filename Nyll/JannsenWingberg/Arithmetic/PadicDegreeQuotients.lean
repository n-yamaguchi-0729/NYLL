/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicDegreeFormula

/-! # Recovering ramification and residue degrees from the extension degree -/

public section

namespace JannsenWingberg

open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]

/-- Dividing the extension degree by the residue degree gives the ramification index. -/
theorem padicFiniteExtension_finrank_div_residueDegree :
    Module.finrank ℚ_[p] K / Module.finrank 𝓀[ℚ_[p]] 𝓀[K] =
      Ideal.ramificationIdx' (𝓂[ℚ_[p]] : Ideal 𝒪[ℚ_[p]]) (𝓂[K] : Ideal 𝒪[K]) := by
  obtain ⟨_, hf, hDegree, _⟩ := padicFiniteExtension_degree_formula p K
  rw [hDegree, Nat.mul_div_cancel _ hf]

/-- Dividing the extension degree by the ramification index gives the residue degree. -/
theorem padicFiniteExtension_finrank_div_ramificationIdx :
    Module.finrank ℚ_[p] K /
        Ideal.ramificationIdx' (𝓂[ℚ_[p]] : Ideal 𝒪[ℚ_[p]]) (𝓂[K] : Ideal 𝒪[K]) =
      Module.finrank 𝓀[ℚ_[p]] 𝓀[K] := by
  obtain ⟨he, _, hDegree, _⟩ := padicFiniteExtension_degree_formula p K
  rw [hDegree, Nat.mul_div_cancel_left _ he]

end JannsenWingberg
