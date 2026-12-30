/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison
public import Nyll.JannsenWingberg.Arithmetic.MarkedCupTransport
public import Nyll.JannsenWingberg.Arithmetic.PadicCharacterDegree
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.PrimeCharacterPairing
public import Nyll.GaloisCohomology.Kummer.Concrete.FiniteCharacterEquiv
import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates

/-!
# Nonvanishing of the actual local mod-`p` character cup

The local Kummer trace detects a nonzero integral character class. A primitive
root identifies the Kummer coefficient with the trivial mod-`p` coefficient.
The finite extension character count supplies a nonzero character.
-/

@[expose] public section

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTheory.Brauer ContinuousCohomology KummerTheory LocalFieldTheory TopRep
open scoped ContRepresentation ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

variable (K : Type u) [Field K] (p : ℕ)

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "M" => separableMuTopRep K p

private def primitiveKummerCoordinates (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ULift.{u} (ZMod p) ≃+ M := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let hζΩ := hζ.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  let down : ULift.{u} (ZMod p) ≃+ ZMod p := AddEquiv.ulift
  exact down.trans (separableMuCoordinates K p hζΩ)

private theorem primitiveKummer_action (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (g : Absolute) (m : M) : (M).ρ g m = m := by
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hbase : (primitiveRoots (n : ℕ) K).Nonempty := ⟨ζ, (mem_primitiveRoots n.pos).mpr hζ⟩
  apply Subtype.ext
  apply Additive.toMul.injective
  exact nthRootsOfUnity_fixed (K := K) (L := Ω) n
    (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) n hbase)
    g (show Additive Ωˣ from m.val).toMul (congrArg Additive.toMul m.property)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- A nonzero character of the actual separable absolute Galois group of a local field
containing a primitive `p`-th root has a nonzero mod-`p` cup with another character. -/
theorem exists_nonzero_characterCup_of_primitiveRoot (hp : p.Prime) (hpK : (p : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (a : ContinuousH1ZMod (p := p) (G := Absolute)) (ha : a ≠ 0) :
    ∃ b : ContinuousH1ZMod (p := p) (G := Absolute),
      continuousH1CupProductLifted (p := p) (G := Absolute) a b ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let e := primitiveKummerCoordinates K p hp hζ
  let n : ℕ+ := ⟨p, hp.pos⟩
  obtain ⟨u, hu⟩ := exists_primeCharacterKummerPairing_eq_one K p hp hpK
    (integralCharacterClass a) (integralCharacterClass_ne_zero ha)
  let y := separableKummerH1Class K n hpK u
  let pair := kummerScalarPairing K p
  let hc := kummerScalarPairing_continuous K p
  let he := kummerScalarPairing_equivariant K p
  have hNonzero : cupOneOne pair hc he (integralCharacterClass a) y ≠ 0 := by
    intro h
    let trace : continuousCohomology 2 M ≃+ ZMod p := localKummerTrace K ⟨p, hp.pos⟩ hpK
    change trace (cupOneOne pair hc he (integralCharacterClass a) y) = 1 at hu
    have hTrace := (congrArg trace h).symm.trans hu
    rw [map_zero] at hTrace
    exact zero_ne_one hTrace
  apply exists_nonzero_characterCup_of_integralCup e (primitiveKummer_action K p hp hζ)
    pair hc he _ a y hNonzero
  intro s t
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective s
  change kummerScalarPairing K p (ULift.up (m : ZMod p)) (e (ULift.up t)) = _
  rw [kummerScalarPairing_intCast, ← map_zsmul e]
  congr 1
  apply ULift.ext
  change m • t = (m : ZMod p) * t
  rw [zsmul_eq_mul]


open ClassFieldTower.Martinet.Shafarevich

private theorem exists_nonzero_separableCharacter [Fact p.Prime]
    (E : Type) [Field E] [CharZero E] [Algebra ℚ_[p] E] [FiniteDimensional ℚ_[p] E]
    {ζ : E} (hζ : IsPrimitiveRoot ζ p) :
    ∃ a : ContinuousH1ZMod (p := p) (G := Gal(SeparableClosure E/E)), a ≠ 0 := by
  let X := absoluteContinuousZModCharacterModP E p
  have hRank : Module.finrank (ZMod p) X = Module.finrank ℚ_[p] E + 2 :=
    finrank_padicExtension_absoluteCharacters p E hζ
  have hRankPos : 0 < Module.finrank (ZMod p) X := by
    rw [hRank]
    exact Nat.succ_pos _
  let : Nontrivial X := Module.nontrivial_of_finrank_pos hRankPos
  obtain ⟨χ, hχ⟩ := exists_ne (0 : X)
  let e := KummerTheory.absoluteGaloisClosureEquiv E (SeparableClosure E)
  let f := ContinuousMonoidHom.ofClass e
  let character : Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod p) := Additive.toMul χ
  let a := h1OfCharacter (character.comp f)
  refine ⟨a, fun ha => hχ ?_⟩
  apply Additive.toMul.injective
  apply ContinuousMonoidHom.ext
  intro σ
  obtain ⟨τ, rfl⟩ := e.surjective σ
  have hValue := DFunLike.congr_fun ha (Additive.ofMul τ)
  change Multiplicative.toAdd (character (e τ)) = 0 at hValue
  exact congrArg Multiplicative.ofAdd hValue

/-- Every finite extension of `ℚ_p` containing a primitive `p`-th root has a nonzero
cup product of continuous mod-`p` characters. -/
theorem finiteExtensionHasNonzeroCup [Fact p.Prime] : FiniteExtensionHasNonzeroCup p := by
  intro E _ _ _ _ ζ hζ
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField ℚ_[p] E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel ℚ_[p] E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField ℚ_[p] E
  have hp := (Fact.out : p.Prime)
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨a, ha⟩ := exists_nonzero_separableCharacter p E hζ
  obtain ⟨b, hb⟩ := exists_nonzero_characterCup_of_primitiveRoot E p hp hpE hζ a ha
  exact exists_nonzero_absoluteCup_of_separable E ⟨a, b, hb⟩

end

end JannsenWingberg.Arithmetic
