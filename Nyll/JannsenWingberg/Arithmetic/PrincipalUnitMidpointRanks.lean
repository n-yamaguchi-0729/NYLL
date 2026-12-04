/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitGradedRepresentation
public import Nyll.JannsenWingberg.Arithmetic.PadicResidueCharacteristic
import Mathlib.FieldTheory.Finiteness
import Nyll.ClassFieldTheory.Theorems.HilbertSymbols.PowerClassGroupFinite
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueExtension
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitFrobenius
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitMidpointDimension

/-! # Ranks of the actual principal-unit flag at the midpoint -/

public section

namespace LocalFieldTheory

open ClassFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] (p : ℕ+)
  [ValuativeRel K] [ValuativeRel L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]

/-- The actual principal-unit images in the power classes form a descending flag. -/
theorem principalUnitPowerClassSubmodule_antitone :
    letI := powerClassZModModule L p
    Antitone (fun i => (principalUnitPowerClassSubrepresentation K L p i).toSubmodule) := by
  let := powerClassZModModule L p
  intro i j hij x hx
  change x.toMul ∈ (fieldPrincipalUnits L j).map (powerClass L p) at hx
  change x.toMul ∈ (fieldPrincipalUnits L i).map (powerClass L p)
  exact Subgroup.map_mono (Subgroup.map_mono (principalUnits_antitone L hij)) hx

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharP 𝓀[L] (p : ℕ)]

/-- At a positive depth below the cutoff, the power-class grade has the residue-field rank
at each depth prime to the residue characteristic and vanishes at its multiples. -/
theorem finrank_principalUnitPowerClass_grade {k i : ℕ} (hp : (p : ℕ).Prime)
    (hprime : ((p : ℕ) : 𝒪[L]) ∈ (𝓂[L] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[L]))
    (hi : 1 ≤ i) (hic : i < (p : ℕ) * k) :
    letI := powerClassZModModule L p
    letI := ZMod.algebra 𝓀[L] (p : ℕ)
    let U := fun j => (principalUnitPowerClassSubrepresentation K L p j).toSubmodule
    Module.finrank (ZMod (p : ℕ)) (U i ⧸ (U (i + 1)).comap (U i).subtype) =
      if (p : ℕ) ∣ i then 0 else Module.finrank (ZMod (p : ℕ)) 𝓀[L] := by
  let := powerClassZModModule L p
  let := ZMod.algebra 𝓀[L] (p : ℕ)
  let := principalUnitsSuccQuotZModModule L p i hi
  have : Fact (p : ℕ).Prime := ⟨hp⟩
  let U := fun j => (principalUnitPowerClassSubrepresentation K L p j).toSubmodule
  change Module.finrank (ZMod (p : ℕ)) (U i ⧸ (U (i + 1)).comap (U i).subtype) = _
  by_cases hd : (p : ℕ) ∣ i
  · rw [ite_eq_left hd]
    obtain ⟨j, rfl⟩ := hd
    have hj : 1 ≤ j := by
      by_contra! h
      have hj0 : j = 0 := by omega
      rw [hj0, Nat.mul_zero] at hi
      exact Nat.not_succ_le_zero 0 hi
    have hjk : j < k := Nat.lt_of_mul_lt_mul_left hic
    have hb : (p : ℕ) * j < j + ((p : ℕ) - 1) * k := by
      have hl := Nat.mul_lt_mul_of_pos_left hjk (Nat.sub_pos_of_lt hp.one_lt)
      calc
        _ = ((p : ℕ) - 1 + 1) * j := by rw [Nat.sub_add_cancel hp.one_lt.le]
        _ = ((p : ℕ) - 1) * j + j := by rw [Nat.add_mul, one_mul]
        _ < _ := by omega
    have he := map_fieldPrincipalUnits_powerClass_eq_succ_mul L p hj hprime hb
    have hU : U ((p : ℕ) * j) = U ((p : ℕ) * j + 1) := by
      ext x
      change x.toMul ∈ (fieldPrincipalUnits L ((p : ℕ) * j)).map (powerClass L p) ↔
        x.toMul ∈ (fieldPrincipalUnits L ((p : ℕ) * j + 1)).map (powerClass L p)
      rw [he]
    have htop : (U ((p : ℕ) * j + 1)).comap (U ((p : ℕ) * j)).subtype = ⊤ := by
      rw [← hU, Submodule.comap_subtype_self]
    have : Subsingleton
        (U ((p : ℕ) * j) ⧸ (U ((p : ℕ) * j + 1)).comap (U ((p : ℕ) * j)).subtype) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact Module.finrank_zero_of_subsingleton
  · rw [ite_eq_right hd]
    let e := principalUnitGradedPowerClassRepresentationEquiv K L p hi hp hprime hic hd
    let d := principalUnitsSuccQuotAddEquivResidue L i hi
    let d' := LinearEquiv.ofBijective (d.toAddMonoidHom.toZModLinearMap (p : ℕ)) d.bijective
    exact e.toLinearEquiv.finrank_eq.symm.trans d'.finrank_eq

/-- The original finite power-class flag gives its full below-cutoff rank and the exact
half-dimension at the midpoint. -/
theorem finrank_principalUnitPowerClass_midpoint {k : ℕ} (hp : (p : ℕ).Prime)
    (hp2 : (p : ℕ) ≠ 2) (hk : 0 < k) (hP : ((p : ℕ) : L) ≠ 0)
    (hprime : ((p : ℕ) : 𝒪[L]) ∈ (𝓂[L] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[L])) :
    letI := powerClassZModModule L p
    letI := ZMod.algebra 𝓀[L] (p : ℕ)
    let U := fun i => (principalUnitPowerClassSubrepresentation K L p i).toSubmodule
    let c := (p : ℕ) * k
    let h := c / 2 + 1
    let S := U 1 ⧸ (U c).comap (U 1).subtype
    let P := U h ⧸ (U c).comap (U h).subtype
    Module.finrank (ZMod (p : ℕ)) S =
        (((p : ℕ) - 1) * k) * Module.finrank (ZMod (p : ℕ)) 𝓀[L] ∧
      2 * Module.finrank (ZMod (p : ℕ)) P = Module.finrank (ZMod (p : ℕ)) S := by
  let := powerClassZModModule L p
  let := ZMod.algebra 𝓀[L] (p : ℕ)
  have : Fact (p : ℕ).Prime := ⟨hp⟩
  let : Finite (PowerClassGroup L p) := powerClassGroup_finite L p hP
  let : FiniteDimensional (ZMod (p : ℕ)) (Additive (PowerClassGroup L p)) :=
    Module.Finite.of_finite
  exact JannsenWingberg.Arithmetic.finrank_principalUnit_midpoint_of_grades
    (fun i => (principalUnitPowerClassSubrepresentation K L p i).toSubmodule)
    (principalUnitPowerClassSubmodule_antitone K L p)
    (p : ℕ) k (Module.finrank (ZMod (p : ℕ)) 𝓀[L]) hp hp2 hk
    (fun _ hi hic => finrank_principalUnitPowerClass_grade K L p hp hprime hi hic)

section Padic

omit [Algebra K L] [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [IsIntegralClosure 𝒪[L] 𝒪[K] L] in
/-- The residue-field rank over the prime field equals the residue degree over the native
residue field of the p-adic base. -/
theorem finrank_padicResidue_eq_primeField [Fact (p : ℕ).Prime]
    [Algebra ℚ_[(p : ℕ)] L]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[(p : ℕ)]) (ValuativeRel.valuation L)] :
    letI := ZMod.algebra 𝓀[L] (p : ℕ)
    Module.finrank 𝓀[ℚ_[(p : ℕ)]] 𝓀[L] =
      Module.finrank (ZMod (p : ℕ)) 𝓀[L] := by
  let := ZMod.algebra 𝓀[L] (p : ℕ)
  have hc : Nat.card 𝓀[ℚ_[(p : ℕ)]] = (p : ℕ) :=
    (Nat.card_congr (padicNativeResidueEquivZMod (p : ℕ)).toEquiv).trans (Nat.card_zmod _)
  have h₁ := Module.natCard_eq_pow_finrank (K := 𝓀[ℚ_[(p : ℕ)]]) (V := 𝓀[L])
  have h₂ := Module.natCard_eq_pow_finrank (K := ZMod (p : ℕ)) (V := 𝓀[L])
  rw [hc] at h₁
  rw [Nat.card_zmod] at h₂
  exact Nat.pow_right_injective (Fact.out : (p : ℕ).Prime).two_le (h₁.symm.trans h₂)

/-- In a finite p-adic extension with ramification index `(p-1)k`, the midpoint interval has
half the extension degree and the full principal-unit interval has the extension degree. -/
theorem finrank_padicPrincipalUnitPowerClass_midpoint (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (q : ℕ+) [Fact (q : ℕ).Prime]
    [Algebra ℚ_[(q : ℕ)] F] [FiniteDimensional ℚ_[(q : ℕ)] F]
    [Algebra.IsSeparable ℚ_[(q : ℕ)] F]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[(q : ℕ)]) (ValuativeRel.valuation F)]
    [IsIntegralClosure 𝒪[F] 𝒪[ℚ_[(q : ℕ)]] F] {k : ℕ} (hq2 : (q : ℕ) ≠ 2)
    (hk : 0 < k)
    (he : (𝓂[F] : Ideal 𝒪[F]).ramificationIdx 𝒪[ℚ_[(q : ℕ)]] = ((q : ℕ) - 1) * k)
    (hprime : ((q : ℕ) : 𝒪[F]) ∈ (𝓂[F] ^ (((q : ℕ) - 1) * k) : Ideal 𝒪[F])) :
    letI := powerClassZModModule F q
    let U := fun i => (principalUnitPowerClassSubrepresentation ℚ_[(q : ℕ)] F q i).toSubmodule
    let c := (q : ℕ) * k
    let h := c / 2 + 1
    let S := U 1 ⧸ (U c).comap (U 1).subtype
    let P := U h ⧸ (U c).comap (U h).subtype
    Module.finrank (ZMod (q : ℕ)) S = Module.finrank ℚ_[(q : ℕ)] F ∧
      Module.finrank (ZMod (q : ℕ)) P = Module.finrank ℚ_[(q : ℕ)] F / 2 := by
  let := powerClassZModModule F q
  have : CharP 𝓀[F] (q : ℕ) := charP_residue_of_padicValuationExtension (q : ℕ) F
  let := ZMod.algebra 𝓀[F] (q : ℕ)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[(q : ℕ)] F).injective
  have hq : (q : ℕ).Prime := Fact.out
  have hP : ((q : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have h₀ : (𝓂[ℚ_[(q : ℕ)]] : Ideal 𝒪[ℚ_[(q : ℕ)]]) ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal _)
      (IsDiscreteValuationRing.not_isField _)
  have hdegree :=
    maximalIdeal_ramificationIdx_mul_residue_finrank_eq_finrank_of_isIntegralClosure ℚ_[(q : ℕ)] F
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ h₀, he,
    finrank_padicResidue_eq_primeField F q] at hdegree
  obtain ⟨hS, hMid⟩ :=
    finrank_principalUnitPowerClass_midpoint ℚ_[(q : ℕ)] F q hq hq2 hk hP hprime
  have hTotal := hS.trans hdegree
  exact ⟨hTotal, by omega⟩

end Padic

end LocalFieldTheory
