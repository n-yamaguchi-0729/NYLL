/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ValuationExactSequence
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueUnits
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.UnitTopology
import Mathlib.FieldTheory.Perfect

/-! # The valuation line of the prime power-class module -/

public section

namespace LocalFieldTheory

open ClassFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

variable (K : Type*) [Field K] (p : ℕ+)

private theorem powerClass_pow_eq_one (x : Kˣ) :
    powerClass K p (x ^ (p : ℕ)) = 1 := by
  change QuotientGroup.mk' ((powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) (x ^ (p : ℕ)) = 1
  exact (QuotientGroup.eq_one_iff (N := (powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) _).mpr
    ⟨x, rfl⟩

variable [ValuativeRel K] [Fact (p : ℕ).Prime] [Finite 𝓀[K]] [CharP 𝓀[K] (p : ℕ)]

/-- The residue field contributes no prime power class. The original first
principal-unit subgroup and all integer units have the same image in power classes. -/
theorem map_fieldPrincipalUnits_one_powerClass_eq_integerUnits :
    (fieldPrincipalUnits K 1).map (powerClass K p) =
      (localBaseUnitSubgroup K).map (powerClass K p) := by
  apply le_antisymm
  · apply Subgroup.map_mono
    rintro _ ⟨u, _, rfl⟩
    exact ⟨u, rfl⟩
  · let f := integerUnitsToFieldUnits K
    let r := integerUnitsToResidueUnits K
    let q := powerClass K p
    rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    let : Finite (ResidueUnits K) := inferInstanceAs (Finite 𝓀[K]ˣ)
    have hF : Function.Surjective (fun z : ResidueUnits K => z ^ (p : ℕ)) := by
      apply Finite.surjective_of_injective
      intro z y hzy
      apply Units.ext
      apply frobenius_inj 𝓀[K] (p : ℕ)
      exact congrArg Units.val hzy
    obtain ⟨w, hw⟩ := hF (r u)
    change w ^ (p : ℕ) = r u at hw
    obtain ⟨v, hv⟩ := integerUnitsToResidueUnits_surjective K w
    let u₁ := u / v ^ (p : ℕ)
    have hu₁ : u₁ ∈ principalUnits K 1 := by
      apply (integerUnitsToResidueUnits_eq_one_iff_mem_principalUnits_one K _).mp
      change r (u / v ^ (p : ℕ)) = 1
      rw [map_div, map_pow, show r v = w from hv, hw, div_self']
    refine ⟨f u₁, ⟨u₁, hu₁, rfl⟩, ?_⟩
    change q (f (u / v ^ (p : ℕ))) = q (f u)
    rw [map_div, map_div, map_pow, powerClass_pow_eq_one, div_one]

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The actual quotient of the prime power classes by the image of the first
principal units is the original valuation reduced modulo the residue prime. -/
noncomputable def powerClassModuloPrincipalUnitsEquivZMod :
    PowerClassGroup K p ⧸ (fieldPrincipalUnits K 1).map (powerClass K p) ≃*
      Multiplicative (ZMod (p : ℕ)) := by
  let q := powerClass K p
  let v := valuationMap K
  let c : Kˣ →* Multiplicative (ZMod (p : ℕ)) :=
    ((Int.castAddHom (ZMod (p : ℕ))).comp v).toMultiplicative
  have hcVal (x : Kˣ) : (c x).toAdd = ((v (Additive.ofMul x) : ℤ) : ZMod (p : ℕ)) := rfl
  have hcPow (x : Kˣ) : c (x ^ (p : ℕ)) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [hcVal, valuationMap_ofMul_pow, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    rfl
  let d : PowerClassGroup K p →* Multiplicative (ZMod (p : ℕ)) :=
    QuotientGroup.lift ((powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) c (by
      rintro _ ⟨x, rfl⟩
      exact MonoidHom.mem_ker.mpr (hcPow x))
  have hd (x : Kˣ) : d (q x) = c x := rfl
  have hsurj : Function.Surjective d := by
    intro b
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective b.toAdd
    obtain ⟨x, hx⟩ := valuationMap_surjective K n
    refine ⟨q x.toMul, Multiplicative.toAdd.injective ?_⟩
    rw [hd, hcVal]
    change ((valuationMap K x : ℤ) : ZMod (p : ℕ)) = _
    exact (congrArg (fun z : ℤ => (z : ZMod (p : ℕ))) hx).trans hn
  have hker : (localBaseUnitSubgroup K).map q = d.ker := by
    ext u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective ((powMonoidHom (p : ℕ) : Kˣ →* Kˣ).range) u
    change q x ∈ (localBaseUnitSubgroup K).map q ↔ d (q x) = 1
    rw [hd]
    constructor
    · rintro ⟨y, hy, hq⟩
      have hv : v (Additive.ofMul y) = 0 := by
        obtain ⟨w, rfl⟩ := hy
        exact v_integerUnitsToFieldUnits K w
      rw [← hd x, ← hq, hd]
      exact Multiplicative.toAdd.injective (by rw [hcVal, hv, Int.cast_zero]; rfl)
    · intro hx
      have hx₀ : (p : ℤ) ∣ v (Additive.ofMul x) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((hcVal x).symm.trans (congrArg _ hx))
      obtain ⟨n, hn⟩ := hx₀
      obtain ⟨y, hy⟩ := valuationMap_surjective K n
      let z := x / y.toMul ^ (p : ℕ)
      have hz : v (Additive.ofMul z) = 0 := by
        change v (Additive.ofMul (x / y.toMul ^ (p : ℕ))) = 0
        rw [valuationMap_ofMul_div, valuationMap_ofMul_pow, hn]
        change (p : ℤ) * n - (p : ℤ) * valuationMap K y = 0
        rw [hy, sub_self]
      refine ⟨z, (integerUnitsToFieldUnits_mem_range_iff_valuationMap_eq_zero K z).mpr hz, ?_⟩
      change q (x / y.toMul ^ (p : ℕ)) = q x
      rw [map_div, powerClass_pow_eq_one, div_one]
  exact QuotientGroup.liftEquiv _ hsurj
    ((map_fieldPrincipalUnits_one_powerClass_eq_integerUnits K p).trans hker)

/-- The quotient by principal units records the original normalized valuation of a
unit representative, reduced modulo the coefficient prime. -/
theorem powerClassModuloPrincipalUnitsEquivZMod_apply_powerClass (x : Kˣ) :
    ((powerClassModuloPrincipalUnitsEquivZMod K p)
      (QuotientGroup.mk (powerClass K p x))).toAdd =
      ((valuationMap K (Additive.ofMul x) : ℤ) : ZMod (p : ℕ)) := by
  rfl

/-- A prime power class comes from the first principal units exactly when its
normalized valuation is divisible by the coefficient prime. -/
theorem powerClass_mem_map_fieldPrincipalUnits_one_iff_dvd_valuation (x : Kˣ) :
    powerClass K p x ∈ (fieldPrincipalUnits K 1).map (powerClass K p) ↔
      ((p : ℕ) : ℤ) ∣ valuationMap K (Additive.ofMul x) := by
  let e := powerClassModuloPrincipalUnitsEquivZMod K p
  let a : PowerClassGroup K p ⧸ (fieldPrincipalUnits K 1).map (powerClass K p) :=
    QuotientGroup.mk (powerClass K p x)
  have ha := powerClassModuloPrincipalUnitsEquivZMod_apply_powerClass K p x
  change (e a).toAdd = _ at ha
  refine (QuotientGroup.eq_one_iff (powerClass K p x)).symm.trans
    ((map_eq_one_iff e e.injective).symm.trans ?_)
  exact ⟨fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (ha.symm.trans (congrArg Multiplicative.toAdd h)),
    fun h => Multiplicative.toAdd.injective
      (ha.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h))⟩

end LocalFieldTheory
