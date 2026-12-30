/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitGradedRepresentation
public import Nyll.JannsenWingberg.FiniteAlgebra.FiltrationIntervalProjectivity
public import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationQuotients
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitFrobenius

/-! # Projectivity of a principal-unit power-class interval -/

public section

namespace LocalFieldTheory

open ClassFieldTheory ProCGroups.FiniteAlgebra Representation
open scoped MonoidAlgebra ValuativeRel

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] (p : ℕ+)
  [ValuativeRel K] [ValuativeRel L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] [IsGalois K L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [IsDiscreteValuationRing 𝒪[L]] [Finite 𝓀[L]] [CharP 𝓀[L] (p : ℕ)]

/-- The actual interval between any positive depth and the cutoff is projective
in the power-class filtration of a tame finite local Galois extension. -/
theorem principalUnitPowerClass_interval_projective {a k : ℕ} (ha : 1 ≤ a)
    (hak : a ≤ (p : ℕ) * k) (hp : (p : ℕ).Prime)
    (hprime : ((p : ℕ) : 𝒪[L]) ∈ (𝓂[L] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[L]))
    (hTame : ¬ (p : ℕ) ∣ (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K]) :
    letI := powerClassZModModule L p
    let S := fun i => (principalUnitPowerClassSubrepresentation K L p i).asSubmodule
    Module.Projective (ZMod (p : ℕ))[Gal(L/K)]
      (S a ⧸ (S ((p : ℕ) * k)).comap (S a).subtype) := by
  let := powerClassZModModule L p
  let : Fact (p : ℕ).Prime := ⟨hp⟩
  let A := principalUnitPowerClassSubrepresentation K L p
  let S := fun i => (A i).asSubmodule
  have hS : Antitone S := by
    intro i j hij x hx
    change ((powerClassRepresentation K L p).asModuleEquiv x).toMul ∈
      (fieldPrincipalUnits L j).map (powerClass L p) at hx
    change ((powerClassRepresentation K L p).asModuleEquiv x).toMul ∈
      (fieldPrincipalUnits L i).map (powerClass L p)
    exact Subgroup.map_mono (Subgroup.map_mono (principalUnits_antitone L hij)) hx
  apply projective_of_filtered_interval S hS hak
  intro i hai hik
  have hi : 1 ≤ i := ha.trans hai
  by_cases hdiv : (p : ℕ) ∣ i
  · obtain ⟨m, hm⟩ := hdiv
    have hmPos : 1 ≤ m := by
      by_contra! h
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      rw [hm0, mul_zero] at hm
      omega
    have hmLt : m < k := by
      rw [hm] at hik
      exact Nat.lt_of_mul_lt_mul_left hik
    have hdepth : (p : ℕ) * m < m + ((p : ℕ) - 1) * k := by
      have he : (p : ℕ) * m = ((p : ℕ) - 1) * m + m := calc
        _ = ((p : ℕ) - 1 + 1) * m := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = _ := by rw [Nat.add_mul, one_mul]
      have hlt := Nat.mul_lt_mul_of_pos_left hmLt (Nat.sub_pos_of_lt hp.one_lt)
      omega
    have hEq := map_fieldPrincipalUnits_powerClass_eq_succ_mul L p hmPos hprime hdepth
    rw [← hm] at hEq
    have hEqS : S i = S (i + 1) := by
      ext x
      change ((powerClassRepresentation K L p).asModuleEquiv x).toMul ∈
        (fieldPrincipalUnits L i).map (powerClass L p) ↔
        ((powerClassRepresentation K L p).asModuleEquiv x).toMul ∈
          (fieldPrincipalUnits L (i + 1)).map (powerClass L p)
      rw [hEq]
    have hTop : (S (i + 1)).comap (S i).subtype = ⊤ := by
      rw [← hEqS]
      exact Submodule.comap_subtype_self _
    rw [hTop]
    infer_instance
  · let D := principalUnitPowerClassSuccessor K L p i
    let e := Subrepresentation.comapQuotientAsModuleEquiv (A i) (A (i + 1)) D rfl
    let : Module.Projective (ZMod (p : ℕ))[Gal(L/K)] D.quotient.asModule :=
      principalUnitGradedPowerClass_projective_of_tame K L p hi hp hprime hik hdiv hTame
    exact Module.Projective.of_equiv e.symm

end LocalFieldTheory
