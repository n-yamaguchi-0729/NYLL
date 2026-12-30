/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicIntegralH1Free
public import Nyll.JannsenWingberg.Arithmetic.MarkedIntegralKummerFixedField
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The original p-adic degree and actual finite tame multiplicity in H1 -/

public section

open ClassFieldTheory LocalFieldTheory ClassFieldTower.ProP
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

universe u v

attribute [local instance] continuousH1ZModModule

/-- At an actual finite Galois level, the coefficient rank of H1 is the
original base degree times the size of that same finite Galois quotient,
plus the two scalar coordinates. No group-algebra decomposition is asserted. -/
theorem nonempty_padicGaloisExtension_integralH1Equiv
    (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L]
    [Algebra ℚ_[p] K] [Algebra K L] [Algebra ℚ_[p] L] [IsScalarTower ℚ_[p] K L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional K L] [IsGalois K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation L)]
    (Δ : Type*) [Group Δ] (g : Δ ≃* Gal(L/K))
    (s : ℕ) (hs : 0 < s) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ s)) :
    Nonempty ((Fin (Module.finrank ℚ_[p] K * Nat.card Δ + 2) → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := Gal(SeparableClosure L/L))) := by
  have hCard : Nat.card Δ = Module.finrank K L :=
    (Nat.card_congr g.toEquiv).trans (IsGalois.card_aut_eq_finrank K L)
  have hDegree : Module.finrank ℚ_[p] L = Module.finrank ℚ_[p] K * Nat.card Δ := by
    rw [hCard]
    exact (Module.finrank_mul_finrank ℚ_[p] K L).symm
  have hFree := nonempty_padicFiniteExtension_integralH1Equiv p L s hs hζ
  rw [hDegree] at hFree
  exact hFree

/-- The actual marked open subgroup of a finite extension of `Qp` has free
integral degree-one characters, with rank computed from the original base
algebra and the same finite tame quotient. The fixed field, its local topology,
and the Kummer comparison are constructed from the specified projection and
section. No first-layer freeness or replacement absolute group is assumed. -/
theorem nonempty_markedPadicIntegralH1Equiv
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (s : ℕ) (hs : 0 < s)
    {T : Type v} [Group T] [TopologicalSpace T]
    (π : Gal(SeparableClosure K/K) →ₜ* T)
    (t : T →ₜ* Gal(SeparableClosure K/K))
    (ht : π.comp t = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* (ZMod (p ^ s))ˣ)
    (hJ : J.toSubgroup ≤ χ.ker)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (hAct : ∀ g : Gal(SeparableClosure K/K),
      g ζ = ζ ^ (↑(χ (π g)) : ZMod (p ^ s)).val) :
    Nonempty ((Fin (Module.finrank ℚ_[p] K * Nat.card (T ⧸ J.toSubgroup) + 2) →
      ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := (markedPreimage π J).toOpenSubgroup)) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let n : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
  let U := (markedPreimage π J).toOpenSubgroup
  let E := IntermediateField.fixedField U.toSubgroup
  let : Module (ZMod (p ^ s)) (Additive (ClassFieldTheory.PowerClassGroup E n)) :=
    powerClassZModModule E n
  obtain ⟨hFinite, hFix, hData⟩ :=
    exists_markedIntegralKummerFixedField K n π t ht J χ hJ hζ hAct
  let : FiniteDimensional K E := hFinite
  obtain ⟨ζE, hζE, gE, eK, _, _, _, _⟩ := hData
  let aE : Algebra ℚ_[p] E := inferInstance
  let : Algebra ℚ_[p] E := aE
  let : Module ℚ_[p] E := aE.toModule
  let : IsScalarTower ℚ_[p] K E := inferInstance
  let hFiniteQp : FiniteDimensional ℚ_[p] E := FiniteDimensional.trans ℚ_[p] K E
  let : FiniteDimensional ℚ_[p] E := hFiniteQp
  let normE := @finiteExtensionSpectralNormedField ℚ_[p] E _ _ aE hFiniteQp _ _ _
  let : TopologicalSpace E :=
    normE.toUniformSpace.toTopologicalSpace
  let : ValuativeRel E :=
    @finiteExtensionSpectralValuativeRel ℚ_[p] E _ _ aE hFiniteQp _ _ _
  let : IsNonarchimedeanLocalField E :=
    @finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] E _ _ aE hFiniteQp _ _ _
  let : Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation E) :=
    @finiteExtensionSpectralValuation_hasExtension ℚ_[p] E _ _ aE hFiniteQp _ _ _
  let : IsGalois K E := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  have hCard : Nat.card (T ⧸ J.toSubgroup) = Module.finrank K E :=
    (Nat.card_congr gE.toEquiv).trans (IsGalois.card_aut_eq_finrank K E)
  have hDegree : Module.finrank ℚ_[p] E =
      Module.finrank ℚ_[p] K * Nat.card (T ⧸ J.toSubgroup) := by
    rw [hCard]
    exact (Module.finrank_mul_finrank ℚ_[p] K E).symm
  obtain ⟨eP⟩ := nonempty_padicFiniteExtension_primePowerPowerClassEquiv p E s hs hζE
  let ePower : (Fin (Module.finrank ℚ_[p] E + 2) → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      Additive (PowerClassGroup E n) := eP
  let eCharacter : Additive (PowerClassGroup E n) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := U) := eK
  have hFree : Nonempty ((Fin (Module.finrank ℚ_[p] E + 2) → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := U)) := ⟨ePower.trans eCharacter⟩
  rw [hDegree] at hFree
  exact hFree

end JannsenWingberg.Arithmetic
