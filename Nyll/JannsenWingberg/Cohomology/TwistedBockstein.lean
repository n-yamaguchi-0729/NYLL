/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
import Nyll.JannsenWingberg.Cohomology.HeisenbergCup
import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLinearLifts

/-! # The ordinary Bockstein of a character with a twisted lift -/

public section

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation Topology
open ClassFieldTower.ProP ClassFieldTower.Cohomology
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u

variable (p : ℕ) [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Multiplication on the kernel of prime-square reduction factors through the residue. -/
theorem modPSquareInclusion_mul (a : ZMod p) (x : ZMod (p ^ 2)) :
    modPSquareInclusion p a * x = modPSquareInclusion p (a * modPSquareReduction p x) := by
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hx : modPSquareReduction p x = (x.val : ZMod p) := by
    rw [modPSquareReduction, ZMod.castHom_apply, ZMod.cast_eq_val]
  have ha : modPSquareInclusion p a = ((p * a.val : ℕ) : ZMod (p ^ 2)) :=
    (congrArg (modPSquareInclusion p) (ZMod.natCast_zmod_val a)).symm.trans
      (modPSquareInclusion_natCast p a.val)
  calc
    modPSquareInclusion p a * x = (((p * a.val) * x.val : ℕ) : ZMod (p ^ 2)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ha]
    _ = modPSquareInclusion p ((a.val * x.val : ℕ) : ZMod p) := by
      rw [modPSquareInclusion_natCast, mul_assoc]
    _ = modPSquareInclusion p (a * modPSquareReduction p x) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val a, ← hx]

omit [IsTopologicalGroup G] in
private theorem exists_primeSquare_discrepancy
    (a : ContinuousH1ZMod (p := p) (G := G)) (f : C(G, ZMod (p ^ 2)))
    (hred : ∀ g : G, modPSquareReduction p (f g) = a (Additive.ofMul g)) :
    ∃ b : C(G, ZMod p), ∀ g, modPSquareInclusion p (b g) =
      f g - ((a (Additive.ofMul g)).val : ZMod (p ^ 2)) := by
  let j := modPSquareInclusion p
  let q := modPSquareReduction p
  let s (x : ZMod p) : ZMod (p ^ 2) := (x.val : ZMod (p ^ 2))
  let d (g : G) := f g - s (a (Additive.ofMul g))
  have hs (x : ZMod p) : q (s x) = x := by
    let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    exact (map_natCast q x.val).trans (ZMod.natCast_zmod_val x)
  have hd : Continuous d :=
    f.continuous.sub ((continuous_of_discreteTopology (f := s)).comp a.continuous_toFun)
  have hdK (g : G) : d g ∈ j.range := by
    apply (modPSquareReduction_ker p).le
    apply AddMonoidHom.mem_ker.mpr
    change q (f g - s (a (Additive.ofMul g))) = 0
    rw [map_sub, hred, hs, sub_self]
  choose b hb using hdK
  have hj : IsClosedEmbedding j :=
    .of_continuous_injective_isClosedMap continuous_of_discreteTopology
      (modPSquareInclusion_injective p) (fun _ _ => isClosed_discrete _)
  have hbcont : Continuous b :=
    hj.isEmbedding.continuous_iff.mpr (hd.congr (fun g => (hb g).symm))
  exact ⟨⟨b, hbcont⟩, hb⟩

private theorem normalizedCocycle_twistedBockstein
    (θ a : ContinuousH1ZMod (p := p) (G := G)) (g h : G) :
    (normalizedCocycle (modPBocksteinCocycle p a +
      continuousH1CupHomogeneousTwoCocycleLifted θ a) g h).down =
      modPSquareCarry p (a (Additive.ofMul g)) (a (Additive.ofMul h)) +
        θ (Additive.ofMul g) * a (Additive.ofMul h) := by
  rw [normalizedCocycle_add]
  exact congrArg₂ (· + ·) (normalizedCocycle_modPBocksteinCocycle p a g h)
    (normalizedCocycle_cup_down θ a g h)

private theorem cocycleClass_eq_zero_of_primitive [LocallyCompactSpace G]
    (z : trivialZModPCocyclesLifted p G 2) (b : C(G, ZMod p))
    (hb : ∀ g h : G, b (g * h) = b g + b h + (normalizedCocycle z g h).down) :
    ContinuousCohomology.π (trivialZModPLifted p G) 2 z = 0 := by
  let l : C(G, A p) := ⟨fun g => ULift.up (b g), continuous_uliftUp.comp b.continuous⟩
  have hl (g h : G) : l (g * h) = l g + l h + normalizedCocycle z g h := ULift.ext (hb g h)
  let K := trivialZModPCochainsLifted p G
  let c : K.X 1 := homogeneousPrimitive z l
  have hz : (K.toCycles 1 2).hom c = z := by
    apply topModule_mono_injective_lifted (K.iCycles 2)
    calc
      (K.iCycles 2).hom ((K.toCycles 1 2).hom c) = (K.d 1 2).hom c :=
        ConcreteCategory.congr_hom (K.toCycles_i 1 2) c
      _ = (K.iCycles 2).hom z := homogeneousPrimitive_boundary z l hl
  rw [← hz]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 1 2) c

/-- A twisted continuous lift to the prime-square coefficient realizes the ordinary
Bockstein as the negative cup product with the character of the twist. -/
theorem modPBockstein_eq_neg_cup_of_crossedLift [LocallyCompactSpace G]
    (θ a : ContinuousH1ZMod (p := p) (G := G)) (f : C(G, ZMod (p ^ 2)))
    (hred : ∀ g : G, modPSquareReduction p (f g) = a (Additive.ofMul g))
    (hmul : ∀ g h : G, f (g * h) = f g +
      (1 + modPSquareInclusion p (θ (Additive.ofMul g))) * f h) :
    modPBockstein p a = -continuousH1CupClassLifted θ a := by
  let j := modPSquareInclusion p
  let s (x : ZMod p) : ZMod (p ^ 2) := (x.val : ZMod (p ^ 2))
  let z := modPBocksteinCocycle p a + continuousH1CupHomogeneousTwoCocycleLifted θ a
  have hClass : ContinuousCohomology.π (trivialZModPLifted p G) 2 z =
      modPBockstein p a + continuousH1CupClassLifted θ a :=
    map_add (ContinuousCohomology.π (trivialZModPLifted p G) 2).hom
      (modPBocksteinCocycle p a) (continuousH1CupHomogeneousTwoCocycleLifted θ a)
  apply eq_neg_of_add_eq_zero_left
  rw [← hClass]
  obtain ⟨b, hb⟩ := exists_primeSquare_discrepancy p a f hred
  apply cocycleClass_eq_zero_of_primitive p z b
  intro g h
  apply modPSquareInclusion_injective p
  rw [map_add j, map_add j, hb, hb, hb, normalizedCocycle_twistedBockstein,
    map_add j, modPSquareInclusion_carry]
  change f (g * h) - s (a (Additive.ofMul (g * h))) =
      f g - s (a (Additive.ofMul g)) + (f h - s (a (Additive.ofMul h))) +
      ((s (a (Additive.ofMul g)) + s (a (Additive.ofMul h)) -
        s (a (Additive.ofMul g) + a (Additive.ofMul h))) +
        j (θ (Additive.ofMul g) * a (Additive.ofMul h)))
  rw [hmul, add_mul, one_mul, modPSquareInclusion_mul, hred,
    show a (Additive.ofMul (g * h)) = a (Additive.ofMul g) + a (Additive.ofMul h)
      from map_add a _ _]
  abel

end JannsenWingberg
