/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CharacterDimension
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Nyll.ValuedFieldTheory.LocalField.Padic.UnitDecomposition
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ValuationExtensionContinuous

/-!
# Character degree over the specified `ℚ_p` algebra

For a finite extension with the spectral norm, the given algebra map is continuous in
its normalized valuation topology. It agrees with the canonical mixed-characteristic
map on the dense rational points, identifying their degrees in the character formula.
-/

@[expose] public section

open LocalFieldTheory LocalFieldTheory.DiscreteValuationField
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ClassFieldTower.Martinet.Shafarevich
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

private theorem finrank_eq_of_continuous_padic_algebraMaps {p q : ℕ}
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

/-- In a finite extension of `ℚ_p` containing a primitive `p`-th root, the dimension of
actual continuous mod-`p` characters equals the given extension degree plus two. -/
theorem finrank_padicExtension_absoluteCharacters (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [a : Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    Module.finrank (ZMod p) (absoluteContinuousZModCharacterModP K p) =
      Module.finrank ℚ_[p] K + 2 := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let : NontriviallyNormedField K := finiteExtensionSpectralNormedField ℚ_[p] K
  let : ValuativeRel K := finiteExtensionSpectralValuativeRel ℚ_[p] K
  let : IsNonarchimedeanLocalField K := finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] K
  let : Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K) :=
    finiteExtensionSpectralValuation_hasExtension ℚ_[p] K
  let v := localIntegerValuation K
  let v₀ := localIntegerValuation ℚ_[p]
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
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
  have hCount := finrank_absoluteCharacters_of_primitiveRoot K p hζ hPrime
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
  have hDegree := finrank_eq_of_continuous_padic_algebraMaps hPrime K aCanonical a hCanonical hGiven
  exact hCount.trans (congrArg (· + 2) hDegree)

end JannsenWingberg.Arithmetic
