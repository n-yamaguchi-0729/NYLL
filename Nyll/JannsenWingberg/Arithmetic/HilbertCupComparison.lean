/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.KummerCupEvaluation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Kummer.LocalHilbertSymbol
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.PrimeCharacterStage

/-! # The normalized cup and the local Hilbert symbol -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology KummerTheory LocalClassFieldTheory LocalClassFieldTheory.Kummer
open LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] continuousH1ZModModule

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local notation "Γ" => Gal(SeparableClosure K/K)
local notation "H[" n "]" => ContinuousH1ZMod (p := n) (G := Γ)
local notation "Z[" n "]" => trivialIntegralZModPLifted n Γ

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem integralCharacterClass_eq_cyclic
    (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    (g : Gal(E/K)) (hg : ∀ x : Gal(E/K), x ∈ Subgroup.zpowers g)
    (w : H[Nat.card Gal(E/K)])
    (hw : ∀ σ : Γ, w (Additive.ofMul σ) =
      finiteCyclicGeneratorCoordinate g hg (finiteGaloisRestriction E σ)) :
    integralCharacterClass w =
      π (Z[Nat.card Gal(E/K)]) 1 (finiteCyclicCharacterCrossedHom K E g hg).toCocycle := by
  let X := Z[Nat.card Gal(E/K)]
  let F := forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)
  let i := F.map ((homogeneousCochains X).iCycles 1)
  have hi : Function.Injective i := (ModuleCat.mono_iff_injective i).mp inferInstance
  apply congrArg (π X 1)
  apply hi
  change (homogeneousCochains X).iCycles 1 (characterCrossedHom w).toCocycle =
    (homogeneousCochains X).iCycles 1 (finiteCyclicCharacterCrossedHom K E g hg).toCocycle
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.iCycles_toCocycle]
  apply Subtype.ext
  ext s t
  rw [CrossedHom.homogeneous_apply, CrossedHom.homogeneous_apply]
  have h (σ : Γ) : (characterCrossedHom w).toFun σ =
      (finiteCyclicCharacterCrossedHom K E g hg).toFun σ := ULift.ext (hw σ)
  rw [h s, h t]

/-- The canonical Kummer cup with a prime-order character through a faithful
finite cyclic stage vanishes exactly when the Artin automorphism is trivial. -/
theorem primeCharacterKummerPairing_eq_zero_iff_artin_of_stage
    (E : FiniteGaloisIntermediateField K (SeparableClosure K)) [IsAbelianGalois K E]
    {p : ℕ} (hp : p.Prime) (hpK : (p : K) ≠ 0)
    (e : Gal(E/K) ≃* Multiplicative (ZMod p)) (w : H[p])
    (hw : ∀ σ : Γ, w (Additive.ofMul σ) = (e (finiteGaloisRestriction E σ)).toAdd)
    (a : Kˣ) :
    primeCharacterKummerPairing K ⟨p, hp.pos⟩ hpK (integralCharacterClass w)
      (separableKummerH1Class K ⟨p, hp.pos⟩ hpK a) = 0 ↔
    abelianLocalArtinMap K E a = 1 := by
  obtain ⟨g, hg, hd, hcoord⟩ := exists_primeCoordinate_of_mulEquiv hp e
  subst p
  let n := Nat.card Gal(E/K)
  let : IsCyclic Gal(E/K) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨g, (Subgroup.eq_top_iff' _).2 hg⟩
  have hClass := integralCharacterClass_eq_cyclic K E g hg w (fun σ => by
    have h := hcoord (finiteGaloisRestriction E σ)
    rw [ZMod.castHom_apply, ZMod.cast_id] at h
    exact (hw σ).trans h.symm)
  let N := cyclicKummerOrder K E
  let t := localKummerTrace K (cyclicKummerOrder K E) hpK
    (cyclicKummerCupOfUnit K E g hg a hpK)
  let pairing := fun x : continuousCohomology 1 (Z[n]) =>
    primeCharacterKummerPairing K N hpK x (separableKummerH1Class K N hpK a)
  have hPair : pairing (integralCharacterClass w) = t := congrArg pairing hClass
  change pairing (integralCharacterClass w) = 0 ↔ _
  rw [hPair]
  let q := zmodToRationalCircle n Nat.card_pos
  let c := finiteCyclicArithmeticCharacter g hg
  have hrec : q t = c (Additive.ofMul ((abelianLocalArtinMap K E a)⁻¹)) :=
    localKummerTrace_cyclicKummerCupOfUnit_eq_artin K E g hg a hpK
  constructor
  · intro h
    have h' : c (Additive.ofMul ((abelianLocalArtinMap K E a)⁻¹)) = c 0 :=
      hrec.symm.trans ((congrArg q h).trans ((map_zero q).trans (map_zero c).symm))
    exact inv_eq_one.mp (Additive.ofMul.injective
      (finiteCyclicArithmeticCharacter_injective g hg h'))
  · intro h
    apply zmodToRationalCircle_injective n Nat.card_pos
    change q t = q 0
    rw [hrec, h, inv_one]
    exact (map_zero c).trans (map_zero q).symm

section PrimitiveRoot

variable (p : ℕ) [Fact p.Prime] (hpK : (p : K) ≠ 0)

local notation "Ω" => SeparableClosure K
local notation "N" => (Subtype.mk p (Nat.Prime.pos (Fact.out : Nat.Prime p)) : ℕ+)
local notation "Mu" => separableMuTopRep K p
local notation "κ" => separableKummerH1Class K N hpK

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
private theorem kummerCharacter_zero_iff_restriction
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (w : H[p]) (b : Kˣ)
    (hw : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass w) = κ b) :
    let E := chosenSimpleKummerExtension K N hpK b
    let : IsAbelianGalois K E := chosenSimpleKummerExtension_isAbelianGalois K N hpK
      (show (primitiveRoots p K).Nonempty from ⟨ζ, (mem_primitiveRoots
        (Fact.out : p.Prime).pos).mpr hζ⟩) b
    ∀ σ : Γ, w (Additive.ofMul σ) = 0 ↔ AlgEquiv.restrictNormalHom E σ = 1 := by
  intro E _ σ
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let hRoot := hζ.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  let d := separableMuCoordinates K p hRoot
  have hσ (x : Mu) : (Mu).ρ σ x = x := by
    obtain ⟨y, rfl⟩ := d.surjective x
    have hfix : σ (algebraMap K Ω ζ) = algebraMap K Ω ζ ^ ((1 : ZMod p).val) := by
      rw [ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]
      exact σ.commutes ζ
    simpa only [one_smul] using (separableMuCoordinates_equivariant K p hRoot σ 1 hfix y).symm
  let v := cohomologyOneEvaluation (Mu) σ hσ (κ b)
  let βE : Eˣ := chosenSimpleKummerRootUnit K N hpK b
  let β : Ωˣ := Units.map (algebraMap E Ω).toMonoidHom βE
  let βA : galoisUnitsRep K Ω := (Additive.ofMul β : Additive Ωˣ)
  have hβ : p • βA = baseUnitValue K b := by
    apply Additive.toMul.injective
    change (Units.map (algebraMap E Ω).toMonoidHom βE) ^ p =
      Units.map (algebraMap K Ω).toMonoidHom b
    exact (map_pow (Units.map (algebraMap E Ω).toMonoidHom) βE p).symm.trans
      (congrArg (Units.map (algebraMap E Ω).toMonoidHom)
        (chosenSimpleKummerRootUnit_pow K N hpK b))
  have heval : w (Additive.ofMul σ) = d.symm v :=
    (kummerEvaluationFunctional_map_primitiveCharacter K p hζ σ w hσ).symm.trans
      (congrArg (kummerEvaluationFunctional K p hRoot σ hσ) hw)
  have hr := kummerEvaluation_root_value K N hpK σ hσ b βA hβ
  change v.val = _ at hr
  have hq : (Additive.toMul v.val : Ωˣ) = rootQuotient β σ :=
    congrArg Additive.toMul hr
  rw [heval, ← map_zero d.symm, d.symm.injective.eq_iff]
  calc
    v = 0 ↔ rootQuotient β σ = 1 := by
      rw [← hq]
      exact ⟨fun z => congrArg (fun x : Mu => Additive.toMul x.val) z,
        fun z => Subtype.ext (Additive.toMul.injective z)⟩
    _ ↔ AlgEquiv.restrictNormalHom E σ = 1 := by
      change rootQuotient (Units.map (algebraMap E Ω).toMonoidHom βE) σ = 1 ↔ _
      rw [rootQuotient_map_restrictNormal, ← map_one (Units.map (algebraMap E Ω).toMonoidHom),
        (Units.map_injective (f := (algebraMap E Ω).toMonoidHom)
          (algebraMap E Ω).injective).eq_iff]
      exact chosenSimpleKummerRootQuotient_eq_one_iff K N hpK b _

private theorem stageHilbertSymbol_eq_one_iff (hμ : (primitiveRoots p K).Nonempty) (a b : Kˣ) :
    localHilbertSymbol K N hpK hμ a b = 1 ↔
      chosenSimpleKummerNormResidueAutomorphism K N hpK hμ b a = 1 := by
  let E := chosenSimpleKummerExtension K N hpK b
  let e := nthRootsSubgroupEquivOfPrimitiveRoots K E N hμ
  let c := chosenSimpleKummerRootCharacter K N hpK hμ b
  let g := chosenSimpleKummerNormResidueAutomorphism K N hpK hμ b a
  change e.symm (c g) = 1 ↔ g = 1
  constructor
  · intro h
    apply chosenSimpleKummerRootCharacter_injective K N hpK hμ b
    apply e.symm.injective
    exact h.trans ((congrArg e.symm (map_one c)).trans (map_one e.symm)).symm
  · intro h
    rw [h, map_one, map_one]

/-- The primitive-root-normalized cup of two Kummer characters vanishes exactly when
the local Hilbert symbol is trivial. The symbol evaluates the first character's
Kummer extension on the second character's base unit. -/
theorem modPH2TraceAtPrimitiveRoot_cup_eq_zero_iff_localHilbertSymbol
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (a b : Kˣ) (w v : H[p])
    (hw : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass w) = κ b)
    (hv : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass v) = κ a) :
    let hμ : (primitiveRoots p K).Nonempty :=
      ⟨ζ, (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr hζ⟩
    modPH2TraceAtPrimitiveRoot K p hpK hζ
      (continuousH1CupProductLifted (p := p) (G := Γ) w v) = 0 ↔
    localHilbertSymbol K N hpK hμ a b = 1 := by
  intro hμ
  let L := chosenSimpleKummerExtension K N hpK b
  let : FiniteDimensional K L := chosenSimpleKummerExtension_finiteDimensional K N hpK b
  let : IsAbelianGalois K L := chosenSimpleKummerExtension_isAbelianGalois K N hpK hμ b
  let E : FiniteGaloisIntermediateField K Ω :=
    { toIntermediateField := L
      finiteDimensional := inferInstance
      isGalois := inferInstance }
  let : IsAbelianGalois K E := inferInstanceAs (IsAbelianGalois K L)
  let r := (finiteGaloisRestriction E).toMonoidHom
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  have hz (σ : Γ) : w (Additive.ofMul σ) = 0 ↔ r σ = 1 :=
    kummerCharacter_zero_iff_restriction K p hpK hζ w b hw σ
  have hArtin : localHilbertSymbol K N hpK hμ a b = 1 ↔ abelianLocalArtinMap K E a = 1 := by
    have h := stageHilbertSymbol_eq_one_iff K p hpK hμ a b
    change _ ↔ (abelianLocalArtinMonoidHom K E) a = 1 at h
    rw [← abelianLocalArtinMap_toMonoidHom K E] at h
    exact h
  have hPair := modPH2TraceAtPrimitiveRoot_cup_eq_kummerPairing K p hpK hζ w v
  let P := primeCharacterKummerPairing K N hpK (integralCharacterClass w)
  have hpPair : modPH2TraceAtPrimitiveRoot K p hpK hζ
      (continuousH1CupProductLifted (p := p) (G := Γ) w v) = P (κ a) :=
    hPair.trans (congrArg P hv)
  rw [hpPair, hArtin]
  by_cases hw0 : w = 0
  · have hAll (τ : Gal(E/K)) : τ = 1 := by
      obtain ⟨σ, rfl⟩ := hr τ
      exact (hz σ).mp (by rw [hw0]; rfl)
    refine iff_of_true ?_ (hAll _)
    change P (κ a) = 0
    rw [hw0, map_zero, LinearMap.zero_apply, map_zero] at hpPair
    exact hpPair.symm
  · let χ := (characterOfH1 w).toMonoidHom
    have hker : r.ker ≤ χ.ker := fun σ hσ =>
      Multiplicative.toAdd.injective ((hz σ).mpr hσ)
    let c := r.liftOfSurjective hr ⟨χ, hker⟩
    have hc (σ : Γ) : c (r σ) = χ σ := r.liftOfRightInverse_comp_apply
      (Function.surjInv hr) (Function.rightInverse_surjInv hr) ⟨χ, hker⟩ σ
    have hci : Function.Injective c := by
      apply (injective_iff_map_eq_one c).mpr
      intro τ hτ
      obtain ⟨σ, rfl⟩ := hr τ
      rw [hc] at hτ
      exact (hz σ).mp (congrArg Multiplicative.toAdd hτ)
    have hχ : ∃ σ, χ σ ≠ 1 := by
      by_contra! h
      apply hw0
      ext x
      exact congrArg Multiplicative.toAdd (h x.toMul)
    have hcs : Function.Surjective c := by
      obtain ⟨σ, hσ⟩ := hχ
      exact primeCharacter_surjective (Fact.out : p.Prime) c ⟨r σ, (hc σ).trans_ne hσ⟩
    let e := MulEquiv.ofBijective c ⟨hci, hcs⟩
    exact primeCharacterKummerPairing_eq_zero_iff_artin_of_stage K E Fact.out hpK e w
      (fun σ => congrArg Multiplicative.toAdd (hc σ).symm) a

end PrimitiveRoot

end

end JannsenWingberg.Arithmetic
