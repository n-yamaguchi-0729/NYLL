/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Valuation.Extension
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
import Nyll.ValuedFieldTheory.LocalField.Padic.UnitDecomposition

/-! # The residue characteristic of the canonical p-adic valuation -/

public section

namespace LocalFieldTheory

open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open scoped ValuativeRel

/-- The residue field of the native p-adic valuation is the prime field. -/
noncomputable def padicNativeResidueEquivZMod (p : ℕ) [Fact p.Prime] :
    𝓀[ℚ_[p]] ≃+* ZMod p := by
  let v := padicDVRValuation p
  let w := ValuativeRel.valuation ℚ_[p]
  have h := (Valuation.isEquiv_iff_valuationSubring v w).mp
    (padicDVRValuation_isEquiv_valuativeRelValuation p)
  let e : 𝒪[ℚ_[p]] ≃+* v.valuationSubring :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring h.symm)
  exact (IsLocalRing.ResidueField.mapEquiv e).trans (LocalFieldTheory.Padic.padicResidueEquivZMod p)

/-- The native residue field of a valued extension of the p-adic field has characteristic p. -/
theorem charP_residue_of_padicValuationExtension (q : ℕ) [Fact q.Prime]
    (F : Type*) [Field F] [ValuativeRel F] [Algebra ℚ_[q] F]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[q]) (ValuativeRel.valuation F)] :
    CharP 𝓀[F] q := by
  let e := padicNativeResidueEquivZMod q
  have : CharP 𝓀[ℚ_[q]] q := e.toRingHom.charP e.injective q
  exact charP_of_injective_ringHom (algebraMap 𝓀[ℚ_[q]] 𝓀[F]).injective q

end LocalFieldTheory
