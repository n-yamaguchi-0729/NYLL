/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
public import Nyll.GaloisCohomology.ProP.FreeProPH2Cocycle
public import Nyll.GaloisCohomology.Topology.TrivialDegreeTwoCocycles
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Alternation of the actual continuous cup at every odd cyclic exponent -/

public section

namespace JannsenWingberg

open CategoryTheory TopRep ClassFieldTower.ProP ClassFieldTower.Cohomology
open ClassFieldTower.ProP.FreeProPH2Cocycle
open scoped Topology

universe u

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The normalized cup representative at any cyclic exponent is the product
of the original character values on the two group increments. -/
theorem integralNormalizedCocycle_cup_down
    (a b : ContinuousH1ZMod (p := n) (G := G)) (g h : G) :
    (normalizedCocycle (continuousH1CupHomogeneousTwoCocycleLifted a b) g h).down =
      a (Additive.ofMul g) * b (Additive.ofMul h) := by
  unfold FreeProPH2Cocycle.normalizedCocycle
    TopRep.TrivialDegreeTwoCocycles.normalizedCocycle
    TopRep.TrivialDegreeTwoCocycles.cocycleValue
  change (((trivialZModPCochainsLifted n G).iCycles 2
      (continuousH1CupHomogeneousTwoCocycleLifted a b)).val 1 g (g * h) -
    ((trivialZModPCochainsLifted n G).iCycles 2
      (continuousH1CupHomogeneousTwoCocycleLifted a b)).val 1 1 1).down = _
  rw [iCycles_continuousH1CupHomogeneousTwoCocycleLifted]
  have hValue := continuousH1CupHomogeneousTwoCochainLifted_apply a b (1 : G) g (g * h)
  rw [inv_one, one_mul, inv_mul_cancel_left] at hValue
  have hZero := continuousH1CupHomogeneousTwoCochainLifted_apply a b (1 : G) 1 1
  simp only [inv_one, one_mul, ofMul_one, map_zero, zero_mul] at hZero
  rw [hValue, hZero]
  exact sub_zero _

/-- A continuous character with values in any odd cyclic coefficient has
zero cup with itself, using the actual homogeneous coboundary. -/
theorem integralCharacter_selfCup_eq_zero [LocallyCompactSpace G] (hn : Odd n)
    (a : ContinuousH1ZMod (p := n) (G := G)) :
    continuousH1CupProductLifted (p := n) (G := G) a a = 0 := by
  have hHalf : (2 : ZMod n)⁻¹ * 2 = 1 := by
    rw [mul_comm]
    exact ZMod.coe_mul_inv_eq_one 2 hn.coprime_two_left
  let b : C(G, ULift.{u} (ZMod n)) := ⟨fun g => ULift.up ((2 : ZMod n)⁻¹ *
    a (Additive.ofMul g) ^ 2), by
      let f : ZMod n → ULift.{u} (ZMod n) := fun x => ULift.up ((2 : ZMod n)⁻¹ * x ^ 2)
      exact (continuous_of_discreteTopology : Continuous f).comp a.continuous_toFun⟩
  let z := continuousH1CupHomogeneousTwoCocycleLifted a a
  have hb (g h : G) : b (g * h) = b g + b h + normalizedCocycle z g h := by
    apply ULift.ext
    change (2 : ZMod n)⁻¹ * a (Additive.ofMul (g * h)) ^ 2 =
      (2 : ZMod n)⁻¹ * a (Additive.ofMul g) ^ 2 +
      (2 : ZMod n)⁻¹ * a (Additive.ofMul h) ^ 2 + (normalizedCocycle z g h).down
    rw [integralNormalizedCocycle_cup_down]
    rw [show a (Additive.ofMul (g * h)) = a (Additive.ofMul g) + a (Additive.ofMul h) from
      map_add a (Additive.ofMul g) (Additive.ofMul h)]
    linear_combination hHalf * (a (Additive.ofMul g) * a (Additive.ofMul h))
  let C := trivialZModPCochainsLifted n G
  let c := homogeneousPrimitive z b
  have hcz : (C.toCycles 1 2).hom c = z := by
    apply topModule_mono_injective_lifted (C.iCycles 2)
    calc
      (C.iCycles 2).hom ((C.toCycles 1 2).hom c) = (C.d 1 2).hom c :=
        ConcreteCategory.congr_hom (C.toCycles_i 1 2) c
      _ = (C.iCycles 2).hom z := homogeneousPrimitive_boundary z b hb
  change (C.homologyπ 2).hom z = 0
  rw [← hcz]
  exact ConcreteCategory.congr_hom (C.toCycles_comp_homologyπ 1 2) c

end JannsenWingberg
