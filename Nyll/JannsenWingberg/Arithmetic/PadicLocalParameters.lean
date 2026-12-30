/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Extensions
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.DeepPrincipalUnits
public import Mathlib.Algebra.CharP.Algebra
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
public import Nyll.ValuedFieldTheory.LocalField.Padic.UnitDecomposition
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ValuationExtensionContinuous

/-! # Local parameters from the original finite p-adic algebra -/

public section

open LocalFieldTheory LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

private theorem originalFinrank_eq_of_continuous_padic_algebraMaps {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpq : q = p) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K]
    (a : Algebra ℚ_[q] K) (b : Algebra ℚ_[p] K)
    (ha : Continuous (@algebraMap ℚ_[q] K _ _ a))
    (hb : Continuous (@algebraMap ℚ_[p] K _ _ b)) :
    @Module.finrank ℚ_[q] K _ _ a.toModule = @Module.finrank ℚ_[p] K _ _ b.toModule := by
  subst q
  have hEq : a = b := by
    apply Algebra.algebra_ext
    intro x
    refine (Padic.denseRange_ratCast p).induction_on x (isClosed_eq ha hb) ?_
    intro r
    change (@algebraMap ℚ_[p] K _ _ a) (r : ℚ_[p]) =
      (@algebraMap ℚ_[p] K _ _ b) (r : ℚ_[p])
    simp only [map_ratCast]
  exact congrArg (fun c : Algebra ℚ_[p] K => @Module.finrank ℚ_[p] K _ _ c.toModule) hEq

/-- The normalized local-field characteristic and degree agree with the
original finite p-adic algebra. Equality of the algebra maps is proved from
continuity and the dense rational subfield, so no replacement degree is assumed. -/
theorem padicFiniteExtension_localParameters (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [a : Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)] :
    let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let _ : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    F.residueCharacteristic = p ∧
      Module.finrank ℚ_[F.residueCharacteristic] K = @Module.finrank ℚ_[p] K _ _ a.toModule := by
  intro instCharZero v F context
  let v₀ := localIntegerValuation ℚ_[p]
  have hv : (ValuativeRel.valuation ℚ_[p]).IsEquiv v₀ := by
    apply Valuation.isEquiv_of_val_le_one
    intro x
    change ValuativeRel.valuation ℚ_[p] x ≤ 1 ↔ localIntegerValuation ℚ_[p] x ≤ 1
    rw [localIntegerValuation_apply]
    simpa only [map_one] using
      (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt ℚ_[p])
        (a := ValuativeRel.valuation ℚ_[p] x) (b := 1)).symm
  let : v₀.HasExtension v := localIntegerValuation_hasExtension ℚ_[p] K
  let hvPadic : (padicDVRValuation p).HasExtension v :=
    ValuationTheory.DiscreteValuationField.ValuedExtension.hasExtension_of_isEquiv_base
      ((padicDVRValuation_isEquiv_valuativeRelValuation p).trans hv)
  let : Finite (IsLocalRing.ResidueField (padicDVRValuation p).valuationSubring) :=
    Finite.of_equiv (ZMod p) ((IsLocalRing.ResidueField.mapEquiv
      (padicIntEquivValuationSubring p)).symm.trans PadicInt.residueField).toEquiv.symm
  let F₀ := LocalField.ofWithZeroValuation (padicDVRValuation p)
  let : F₀.toDVF.valuation.HasExtension F.toDVF.valuation := hvPadic
  have hPrime : F.residueCharacteristic = p :=
    (ValuationTheory.DiscreteValuationField.ValuedExtension.residueField_ringChar_eq_of_hasExtension
      F₀.toDVF F.toDVF).trans (LocalFieldTheory.Padic.padic_residueCharacteristic_eq p)
  let q := F.residueCharacteristic
  let aCanonical : Algebra ℚ_[q] K := inferInstance
  let valued : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
  let : TopologicalSpace K := valued.toTopologicalSpace
  let : Valued K (WithZero (Multiplicative ℤ)) := valued
  have hCanonical : Continuous (@algebraMap ℚ_[q] K _ _ aCanonical) :=
    LocalField.continuous_qpadicNumbersAlgebra_ofWithZeroValuation v
  have hGiven : Continuous (@algebraMap ℚ_[p] K _ _ a) := by
    have h := ValuationTheory.DiscreteValuationField.Valuation.continuous_algebraMap_of_hasExtension
      (padicDVRValuation p) v
    rw [LocalFieldTheory.Padic.padicDVRValued_uniformSpace_eq_standard p] at h
    exact h
  have hDegree := originalFinrank_eq_of_continuous_padic_algebraMaps
    hPrime K aCanonical a hCanonical hGiven
  exact ⟨hPrime, hDegree⟩

end JannsenWingberg.Arithmetic
