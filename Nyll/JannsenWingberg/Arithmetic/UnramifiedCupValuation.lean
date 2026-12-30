/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.HilbertCupComparison
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.UnramifiedAbsolute
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.Norm

/-! # The unramified Kummer cup detects normalized valuation modulo the prime -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology ClassFormation KummerTheory LocalClassFieldTheory
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime]

local notation "Γ" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := p) (G := Γ)
local notation "q" => ContinuousMonoidHom.comp
  (zHatReductionMul p (Nat.Prime.pos (Fact.out : Nat.Prime p))) (localResidueDegree K)

/-- The original mod-prime residue-degree character cups with a Kummer class
to zero exactly when the normalized valuation is divisible by the prime. -/
theorem primeCharacterKummerPairing_residueDegree_eq_zero_iff_dvd_valuation
    (hpK : (p : K) ≠ 0) (a : Kˣ) :
    primeCharacterKummerPairing K ⟨p, (Fact.out : p.Prime).pos⟩ hpK
      (integralCharacterClass (h1OfCharacter q))
      (separableKummerH1Class K ⟨p, (Fact.out : p.Prime).pos⟩ hpK a) = 0 ↔
    (p : ℤ) ∣ valuationMap K (Additive.ofMul a) := by
  have hp : p.Prime := Fact.out
  let d : ℕ+ := ⟨p, hp.pos⟩
  let E := unramifiedBrauerStage K d
  let r := (finiteGaloisRestriction E).toMonoidHom
  let f := (q).toMonoidHom
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (SeparableClosure K)
  have hker : r.ker = f.ker := by
    rw [show r.ker = E.toIntermediateField.fixingSubgroup from
      IntermediateField.restrictNormalHom_ker E.toIntermediateField]
    ext g
    exact localFiniteUnramifiedField_mem_fixingSubgroup_iff K p hp.pos g
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := zHatReduction_surjective p hp.pos z.toAdd
    obtain ⟨g, hg⟩ := localResidueDegree_surjective K (Multiplicative.ofAdd x)
    refine ⟨g, Multiplicative.toAdd.injective ?_⟩
    change zHatReduction p hp.pos (localResidueDegree K g).toAdd = z.toAdd
    rw [hg]
    exact hx
  let c := r.liftOfSurjective hr ⟨f, hker.le⟩
  have hc (g : Γ) : c (r g) = f g := r.liftOfRightInverse_comp_apply
    (Function.surjInv hr) (Function.rightInverse_surjInv hr) ⟨f, hker.le⟩ g
  have hci : Function.Injective c := by
    apply (injective_iff_map_eq_one c).mpr
    intro γ hγ
    obtain ⟨g, rfl⟩ := hr γ
    have hmem : g ∈ f.ker := (hc g).symm.trans hγ
    exact (hker.symm ▸ hmem : g ∈ r.ker)
  have hcs : Function.Surjective c := by
    intro z
    obtain ⟨g, hg⟩ := hf z
    exact ⟨r g, (hc g).trans hg⟩
  let e := MulEquiv.ofBijective c ⟨hci, hcs⟩
  refine (primeCharacterKummerPairing_eq_zero_iff_artin_of_stage K E hp hpK e
    (h1OfCharacter q) (fun g => congrArg Multiplicative.toAdd (hc g).symm) a).trans ?_
  change a ∈ (abelianLocalArtinMap K E).toMonoidHom.ker ↔ _
  rw [abelianLocalArtinMap_ker,
    mem_normSubgroup_unramifiedValuation_iff_finrank_dvd_valuation_of_isIntegralClosure,
    localFiniteUnramifiedField_finrank]
  rfl

/-- In a primitive-root coordinate, the cup against the mod-prime residue degree
tests the normalized valuation of the other character's original Kummer class. -/
theorem modPH2TraceAtPrimitiveRoot_residueDegree_cup_eq_zero_iff_dvd_valuation
    (hpK : (p : K) ≠ 0) {ζ : K} (hζ : IsPrimitiveRoot ζ p) (a : Kˣ) (v : H)
    (hv : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass v) =
      separableKummerH1Class K ⟨p, (Fact.out : p.Prime).pos⟩ hpK a) :
    modPH2TraceAtPrimitiveRoot K p hpK hζ
      (continuousH1CupProductLifted (p := p) (G := Γ) (h1OfCharacter q) v) = 0 ↔
    (p : ℤ) ∣ valuationMap K (Additive.ofMul a) := by
  let P := primeCharacterKummerPairing K ⟨p, (Fact.out : p.Prime).pos⟩ hpK
    (integralCharacterClass (h1OfCharacter q))
  have hCup := modPH2TraceAtPrimitiveRoot_cup_eq_kummerPairing K p hpK hζ (h1OfCharacter q) v
  exact (Iff.of_eq (congrArg (· = 0) (hCup.trans (congrArg P hv)))).trans
    (primeCharacterKummerPairing_residueDegree_eq_zero_iff_dvd_valuation K p hpK a)

end JannsenWingberg.Arithmetic
