/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueExtension
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF
public import Nyll.ValuedFieldTheory.LocalField.Padic.PrincipalUnits
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The original degree, ramification index, and residue cardinality -/

public section

namespace JannsenWingberg

open LocalFieldTheory
open scoped ValuativeRel

universe u

/-- The original extension degree equals its actual ramification index times
its actual residue degree. That same positive residue degree is the exponent
in the residue cardinality, without changing the given valued extension. -/
theorem padicFiniteExtension_degree_formula
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)] :
    let e := Ideal.ramificationIdx' (𝓂[ℚ_[p]] : Ideal 𝒪[ℚ_[p]]) (𝓂[K] : Ideal 𝒪[K])
    let f := Module.finrank 𝓀[ℚ_[p]] 𝓀[K]
    0 < e ∧ 0 < f ∧ Module.finrank ℚ_[p] K = e * f ∧ Nat.card 𝓀[K] = p ^ f := by
  intro e f
  let : IsIntegralClosure 𝒪[K] 𝒪[ℚ_[p]] K :=
    localCompleteDVF_integerRing_isIntegralClosure ℚ_[p] K
  have hDegree :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure ℚ_[p] K
  have hProd : 0 < e * f := hDegree.symm ▸ Module.finrank_pos (R := ℚ_[p]) (M := K)
  have he : 0 < e := Nat.pos_of_mul_pos_right hProd
  have hf : 0 < f := Module.finrank_pos (R := 𝓀[ℚ_[p]]) (M := 𝓀[K])
  let eResidue : 𝓀[ℚ_[p]] ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquivPadicInt p)).trans
      (PadicInt.residueField (p := p))
  have hBase : Nat.card 𝓀[ℚ_[p]] = p :=
    (Nat.card_congr eResidue.toEquiv).trans (Nat.card_zmod p)
  have hCard := Module.natCard_eq_pow_finrank (K := 𝓀[ℚ_[p]]) (V := 𝓀[K])
  rw [hBase] at hCard
  exact ⟨he, hf, hDegree.symm, hCard⟩

end JannsenWingberg
