/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.PrimeCharacterPairing
public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison

/-!
# Surjective functionals of the actual local Kummer classes

The finite local Artin map realizes the unit character induced by the functional.
Its cyclic quotient has the given order, so the existing Kummer trace evaluates it.
-/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology LocalClassFieldTheory LocalFieldTheory TopRep
open scoped ValuativeRel

universe u

private theorem exists_cyclicCoordinate_of_mulEquiv {G : Type*} [Group G] [Fintype G]
    {n : ℕ} (e : G ≃* Multiplicative (ZMod n)) :
    ∃ (g : G) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (hd : Nat.card G = n),
      ∀ x, ZMod.castHom (show n ∣ Nat.card G by rw [hd]) (ZMod n)
        (finiteCyclicGeneratorCoordinate g hg x) = (e x).toAdd := by
  let g := e.symm (Multiplicative.ofAdd (1 : ZMod n))
  have hg (x : G) : x ∈ Subgroup.zpowers g := by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (e x).toAdd
    refine ⟨m, e.injective (Multiplicative.toAdd.injective ?_)⟩
    rw [map_zpow, e.apply_symm_apply]
    change m • (1 : ZMod n) = (e x).toAdd
    simpa only [zsmul_eq_mul, mul_one] using hm
  have hd : Nat.card G = n := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod n)
  refine ⟨g, hg, hd, ?_⟩
  intro x
  obtain ⟨m, hm⟩ := hg x
  rw [← hm, finiteCyclicGeneratorCoordinate_zpow, map_intCast, map_zpow, e.apply_symm_apply]
  change (m : ZMod n) = m • (1 : ZMod n)
  rw [zsmul_eq_mul, mul_one]

private theorem integralCharacterClass_surjective {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :
    Function.Surjective (integralCharacterClass (p := n) (G := G)) := by
  let Z := trivialIntegralZModPLifted n G
  intro x
  obtain ⟨z, rfl⟩ := π_surjective Z 1 x
  let c := crossedHomOfCocycle Z z
  let a : ContinuousH1ZMod (p := n) (G := G) :=
    { toFun := fun g => (c.toFun g.toMul).down
      map_zero' := congrArg (fun v : ULift.{u} (ZMod n) => v.down) c.map_one
      map_add' := fun g h => congrArg (fun v : ULift.{u} (ZMod n) => v.down)
        (c.map_mul g.toMul h.toMul)
      continuous_toFun := continuous_uliftDown.comp c.continuous_toFun }
  refine ⟨a, congrArg (π Z 1) ?_⟩
  apply cochain_cocycle_injective Z 1
  rw [CrossedHom.iCycles_toCocycle]
  apply Subtype.ext
  ext s t
  rw [CrossedHom.homogeneous_apply, homogeneous_oneCocycle_eq_difference]
  rfl

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]

local notation "Absolute" => Gal(SeparableClosure K/K)
local notation "Z[" n "]" => trivialIntegralZModPLifted n Absolute
local notation "Mu[" n "]" => separableMuTopRep K n

private theorem exists_class_for_surjectiveKummerFunctional (n : ℕ) (hn : 0 < n)
    (hnK : (n : K) ≠ 0) (ℓ : continuousCohomology 1 (Mu[n]) →+ ZMod n)
    (hℓ : Function.Surjective ℓ) :
    ∃ x : continuousCohomology 1 (Z[n]), ∀ y,
      primeCharacterKummerPairing K ⟨n, hn⟩ hnK x y = ℓ y := by
  let order : ℕ+ := ⟨n, hn⟩
  let κ := separableKummerH1Class K order hnK
  have hκ : Function.Surjective κ := by
    intro y
    obtain ⟨b, hb⟩ := (separableMuH1EquivPowerClasses K order hnK).surjective
      (Multiplicative.ofAdd y)
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨a, congrArg Multiplicative.toAdd hb⟩
  let χ : Kˣ →* Multiplicative (ZMod n) :=
    ℓ.toMultiplicative.comp ((separableMuH1EquivPowerClasses K order hnK).toMonoidHom.comp
      (QuotientGroup.mk' _))
  let P := (powMonoidHom n : Kˣ →* Kˣ).range
  let : Finite (Kˣ ⧸ P) := finite_nthPowerQuotient_of_natCast_ne_zero K n hnK
  let : P.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hP : IsOpen (P : Set Kˣ) :=
    P.isOpen_of_isClosed_of_finiteIndex (isClosed_powerSubgroup K n (Nat.ne_of_gt hn))
  have hle : P ≤ χ.ker := by
    rintro _ ⟨a, rfl⟩
    change χ (a ^ n) = 1
    rw [map_pow]
    apply Multiplicative.toAdd.injective
    change n • (χ a).toAdd = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hχ : Function.Surjective χ := by
    intro b
    obtain ⟨y, hy⟩ := hℓ b.toAdd
    obtain ⟨a, rfl⟩ := hκ y
    exact ⟨a, Multiplicative.toAdd.injective hy⟩
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : Finite (Multiplicative (ZMod n)) := Finite.of_equiv (ZMod n) Multiplicative.ofAdd
  obtain ⟨E, hab, ψ, hψ, hψπ⟩ :=
    exists_finiteLocalArtinCharacterStage K χ (Subgroup.isOpen_mono hle hP)
  let : IsAbelianGalois K E := hab
  have hψs : Function.Surjective ψ := by
    intro z
    obtain ⟨a, ha⟩ := hχ z
    exact ⟨abelianLocalArtinMap K E a, (hψπ a).trans ha⟩
  let e := MulEquiv.ofBijective ψ ⟨hψ, hψs⟩
  obtain ⟨g, hg, hd, hcoord⟩ := exists_cyclicCoordinate_of_mulEquiv e
  subst n
  let : IsCyclic Gal(E/K) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, (Subgroup.eq_top_iff' _).2 hg⟩
  let N := cyclicKummerOrder K E
  let m := (N : ℕ)
  let pair := kummerScalarPairing K m
  let cont := kummerScalarPairing_continuous K m
  let equiv := kummerScalarPairing_equivariant K m
  let z : continuousCohomology 1 (Z[m]) :=
    π _ 1 (finiteCyclicCharacterCrossedHom K E g hg).toCocycle
  let trace := localKummerTrace K N hnK
  refine ⟨-z, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := hκ y
  have hc : finiteCyclicGeneratorCoordinate g hg ((abelianLocalArtinMap K E a)⁻¹) =
      -ℓ (κ a) := by
    have he := hcoord ((abelianLocalArtinMap K E a)⁻¹)
    rw [ZMod.castHom_apply, ZMod.cast_id] at he
    change _ = (ψ ((abelianLocalArtinMap K E a)⁻¹)).toAdd at he
    rw [map_inv, hψπ] at he
    exact he
  have htrace : trace (cyclicKummerCupOfUnit K E g hg a hnK) = -ℓ (κ a) := by
    apply zmodToRationalCircle_injective (Nat.card Gal(E/K)) Nat.card_pos
    rw [localKummerTrace_cyclicKummerCupOfUnit_eq_artin K E g hg a hnK]
    exact congrArg (zmodToRationalCircle _ _) hc
  have hneg := cupOneOne_neg_left pair cont equiv z (κ a)
  have hm := map_neg trace (cyclicKummerCupOfUnit K E g hg a hnK)
  exact (congrArg trace hneg).trans (hm.trans ((congrArg Neg.neg htrace).trans (neg_neg _)))

/-- A surjective residue-valued functional of the actual local Kummer classes
is evaluation against a continuous character by the original Kummer cup and trace. -/
theorem exists_character_for_surjectiveKummerFunctional (n : ℕ) (hn : 0 < n)
    (hnK : (n : K) ≠ 0) (ℓ : continuousCohomology 1 (Mu[n]) →+ ZMod n)
    (hℓ : Function.Surjective ℓ) :
    ∃ a : ContinuousH1ZMod (p := n) (G := Absolute), ∀ y,
      primeCharacterKummerPairing K ⟨n, hn⟩ hnK (integralCharacterClass a) y = ℓ y := by
  obtain ⟨x, hx⟩ := exists_class_for_surjectiveKummerFunctional K n hn hnK ℓ hℓ
  obtain ⟨a, rfl⟩ := integralCharacterClass_surjective n x
  exact ⟨a, hx⟩

end JannsenWingberg.Arithmetic
