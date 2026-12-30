/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
public import Nyll.GaloisCohomology.ProP.FreeProPH2Cocycle

/-! # The actual cyclic Bockstein of a character with a twisted lift -/

public section

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation Topology
open ClassFieldTower.ProP ClassFieldTower.Cohomology
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u

variable (n : ℕ+)

local notation "qNat" => (n : ℕ)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Multiplication on the kernel of cyclic-square reduction factors through
the reduced coefficient. -/
theorem integralSquareInclusion_mul (a : ZMod qNat) (x : ZMod (qNat ^ 2)) :
    integralSquareInclusion n a * x =
      integralSquareInclusion n (a * integralSquareReduction n x) := by
  let : NeZero qNat := ⟨n.pos.ne'⟩
  let : NeZero (qNat ^ 2) := ⟨pow_ne_zero _ n.pos.ne'⟩
  have hx : integralSquareReduction n x = (x.val : ZMod qNat) := by
    rw [integralSquareReduction, ZMod.castHom_apply, ZMod.cast_eq_val]
  have ha : integralSquareInclusion n a = ((qNat * a.val : ℕ) : ZMod (qNat ^ 2)) :=
    (congrArg (integralSquareInclusion n) (ZMod.natCast_zmod_val a)).symm.trans
      (integralSquareInclusion_natCast n a.val)
  calc
    integralSquareInclusion n a * x = (((qNat * a.val) * x.val : ℕ) : ZMod (qNat ^ 2)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ha]
    _ = integralSquareInclusion n ((a.val * x.val : ℕ) : ZMod qNat) := by
      rw [integralSquareInclusion_natCast, mul_assoc]
    _ = integralSquareInclusion n (a * integralSquareReduction n x) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val a, ← hx]

private theorem integralNormalizedCocycle_add
    (z w : trivialZModPCocyclesLifted qNat G 2) (g h : G) :
    normalizedCocycle (z + w) g h = normalizedCocycle z g h + normalizedCocycle w g h := by
  let C := trivialZModPCochainsLifted qNat G
  change ((C.iCycles 2).hom (z + w)).val 1 g (g * h) -
      ((C.iCycles 2).hom (z + w)).val 1 1 1 = _
  rw [map_add]
  change (((C.iCycles 2).hom z).val 1 g (g * h) +
      ((C.iCycles 2).hom w).val 1 g (g * h)) -
      (((C.iCycles 2).hom z).val 1 1 1 + ((C.iCycles 2).hom w).val 1 1 1) =
    (((C.iCycles 2).hom z).val 1 g (g * h) - ((C.iCycles 2).hom z).val 1 1 1) +
      (((C.iCycles 2).hom w).val 1 g (g * h) - ((C.iCycles 2).hom w).val 1 1 1)
  abel

private theorem integralNormalizedCocycle_cup_down
    (a b : ContinuousH1ZMod (p := qNat) (G := G)) (g h : G) :
    (normalizedCocycle (continuousH1CupHomogeneousTwoCocycleLifted a b) g h).down =
      a (Additive.ofMul g) * b (Additive.ofMul h) := by
  unfold FreeProPH2Cocycle.normalizedCocycle
    TopRep.TrivialDegreeTwoCocycles.normalizedCocycle
    TopRep.TrivialDegreeTwoCocycles.cocycleValue
  change (((trivialZModPCochainsLifted qNat G).iCycles 2
      (continuousH1CupHomogeneousTwoCocycleLifted a b)).val 1 g (g * h) -
    ((trivialZModPCochainsLifted qNat G).iCycles 2
      (continuousH1CupHomogeneousTwoCocycleLifted a b)).val 1 1 1).down = _
  rw [iCycles_continuousH1CupHomogeneousTwoCocycleLifted]
  have hValue := continuousH1CupHomogeneousTwoCochainLifted_apply a b (1 : G) g (g * h)
  rw [inv_one, one_mul, inv_mul_cancel_left] at hValue
  have hZero := continuousH1CupHomogeneousTwoCochainLifted_apply a b (1 : G) 1 1
  simp only [inv_one, one_mul, ofMul_one, map_zero, zero_mul] at hZero
  rw [hValue, hZero]
  exact sub_zero _

private theorem normalizedCocycle_twistedBockstein
    (θ a : ContinuousH1ZMod (p := qNat) (G := G)) (g h : G) :
    (normalizedCocycle (integralBocksteinCocycle n a +
      continuousH1CupHomogeneousTwoCocycleLifted θ a) g h).down =
      integralSquareCarry n (a (Additive.ofMul g)) (a (Additive.ofMul h)) +
        θ (Additive.ofMul g) * a (Additive.ofMul h) := by
  rw [integralNormalizedCocycle_add]
  exact congrArg₂ (· + ·) (normalizedCocycle_integralBocksteinCocycle n a g h)
    (integralNormalizedCocycle_cup_down n θ a g h)

private theorem cocycleClass_eq_zero_of_primitive [LocallyCompactSpace G]
    (z : trivialZModPCocyclesLifted qNat G 2) (b : C(G, ZMod qNat))
    (hb : ∀ g h : G, b (g * h) = b g + b h + (normalizedCocycle z g h).down) :
    ContinuousCohomology.π (trivialZModPLifted qNat G) 2 z = 0 := by
  let l : C(G, A qNat) := ⟨fun g => ULift.up (b g), continuous_uliftUp.comp b.continuous⟩
  have hl (g h : G) : l (g * h) = l g + l h + normalizedCocycle z g h := ULift.ext (hb g h)
  let K := trivialZModPCochainsLifted qNat G
  let c : K.X 1 := homogeneousPrimitive z l
  have hz : (K.toCycles 1 2).hom c = z := by
    apply topModule_mono_injective_lifted (K.iCycles 2)
    calc
      (K.iCycles 2).hom ((K.toCycles 1 2).hom c) = (K.d 1 2).hom c :=
        ConcreteCategory.congr_hom (K.toCycles_i 1 2) c
      _ = (K.iCycles 2).hom z := homogeneousPrimitive_boundary z l hl
  rw [← hz]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 1 2) c

/-- A twisted continuous lift to the cyclic-square coefficient realizes the ordinary
Bockstein as the negative cup product with the character of the twist. -/
theorem integralBockstein_eq_neg_cup_of_crossedLift [LocallyCompactSpace G]
    (θ a : ContinuousH1ZMod (p := qNat) (G := G)) (f : C(G, ZMod (qNat ^ 2)))
    (hred : ∀ g : G, integralSquareReduction n (f g) = a (Additive.ofMul g))
    (hmul : ∀ g h : G, f (g * h) = f g +
      (1 + integralSquareInclusion n (θ (Additive.ofMul g))) * f h) :
    integralBockstein n a = -continuousH1CupClassLifted θ a := by
  let j := integralSquareInclusion n
  let s (x : ZMod qNat) : ZMod (qNat ^ 2) := (x.val : ZMod (qNat ^ 2))
  let z := integralBocksteinCocycle n a + continuousH1CupHomogeneousTwoCocycleLifted θ a
  have hClass : ContinuousCohomology.π (trivialZModPLifted qNat G) 2 z =
      integralBockstein n a + continuousH1CupClassLifted θ a :=
    map_add (ContinuousCohomology.π (trivialZModPLifted qNat G) 2).hom
      (integralBocksteinCocycle n a) (continuousH1CupHomogeneousTwoCocycleLifted θ a)
  apply eq_neg_of_add_eq_zero_left
  rw [← hClass]
  let a₀ : C(G, ZMod qNat) :=
    ⟨fun g => a (Additive.ofMul g), a.continuous_toFun⟩
  obtain ⟨b, hb⟩ := exists_integralSquare_discrepancy n a₀ f hred
  apply cocycleClass_eq_zero_of_primitive n z b
  intro g h
  apply integralSquareInclusion_injective n
  rw [map_add j, map_add j, hb, hb, hb, normalizedCocycle_twistedBockstein,
    map_add j, integralSquareInclusion_carry]
  change f (g * h) - s (a (Additive.ofMul (g * h))) =
      f g - s (a (Additive.ofMul g)) + (f h - s (a (Additive.ofMul h))) +
      ((s (a (Additive.ofMul g)) + s (a (Additive.ofMul h)) -
        s (a (Additive.ofMul g) + a (Additive.ofMul h))) +
        j (θ (Additive.ofMul g) * a (Additive.ofMul h)))
  rw [hmul, add_mul, one_mul, integralSquareInclusion_mul, hred,
    show a (Additive.ofMul (g * h)) = a (Additive.ofMul g) + a (Additive.ofMul h)
      from map_add a _ _]
  abel

end JannsenWingberg
