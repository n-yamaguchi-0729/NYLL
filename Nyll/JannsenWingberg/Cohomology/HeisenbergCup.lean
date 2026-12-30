/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionSplitting
public import Mathlib.Tactic.LinearCombination
public import Nyll.JannsenWingberg.Cohomology.Heisenberg

/-!
# Heisenberg lifts and the continuous cup class

For arbitrary `ZMod p` coefficients the determinant group computes actual
continuous cup cocycles; no primality assumption is needed for the lift.
The central-coordinate change is the cochain
`g ↦ (1/2) a(g)b(g)` of §6 in the manuscript.
-/

@[expose] public section

namespace JannsenWingberg

open CategoryTheory TopRep ContRepresentation
open ClassFieldTower.ProP ClassFieldTower.Cohomology
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u

variable {p : ℕ}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The normalized character cup cocycle evaluates to the product of the two increments. -/
theorem normalizedCocycle_cup_down
    (a b : ContinuousH1ZMod (p := p) (G := G)) (g h : G) :
    (normalizedCocycle (continuousH1CupHomogeneousTwoCocycleLifted a b) g h).down =
      a (Additive.ofMul g) * b (Additive.ofMul h) := by
  unfold FreeProPH2Cocycle.normalizedCocycle
    TopRep.TrivialDegreeTwoCocycles.normalizedCocycle
    TopRep.TrivialDegreeTwoCocycles.cocycleValue
  change (((trivialZModPCochainsLifted p G).iCycles 2
      (continuousH1CupHomogeneousTwoCocycleLifted a b)).val 1 g (g * h) -
    ((trivialZModPCochainsLifted p G).iCycles 2
      (continuousH1CupHomogeneousTwoCocycleLifted a b)).val 1 1 1).down = _
  rw [iCycles_continuousH1CupHomogeneousTwoCocycleLifted]
  have hvalue := continuousH1CupHomogeneousTwoCochainLifted_apply a b (1 : G) g (g * h)
  rw [inv_one, one_mul, inv_mul_cancel_left] at hvalue
  have hzero := continuousH1CupHomogeneousTwoCochainLifted_apply a b (1 : G) 1 1
  simp only [inv_one, one_mul, ofMul_one, map_zero, zero_mul] at hzero
  rw [hvalue, hzero]
  exact sub_zero _

variable {half : ZMod p}

/-- A determinant lift of the two pulled-back characters lifts the original cup cocycle.
On the kernel of the base map, the lift has the same central coordinate as the determinant lift. -/
theorem exists_cupCocycleLift_of_heisenbergLift {U : Type*} [Group U] [TopologicalSpace U]
    [TopologicalSpace (Heisenberg half)] [DiscreteTopology (Heisenberg half)]
    (hhalf : half + half = 1) (f : U →ₜ* G)
    (a b : ContinuousH1ZMod (p := p) (G := G)) (θ : U →ₜ* Heisenberg half)
    (hfirst : ∀ u, (θ u).first = a (Additive.ofMul (f u)))
    (hsecond : ∀ u, (θ u).second = b (Additive.ofMul (f u))) :
    let z := continuousH1CupHomogeneousTwoCocycleLifted a b
    ∃ l : U →ₜ* H2CocycleExtension z,
      (H2CocycleExtension.projection z).comp l = f ∧
      ∀ u, f u = 1 → (l u).left.down = (θ u).central := by
  let z := continuousH1CupHomogeneousTwoCocycleLifted a b
  let ag : G → ZMod p := fun g => a (Additive.ofMul g)
  let bg : G → ZMod p := fun g => b (Additive.ofMul g)
  let k : G → ZMod p := fun g => half * (ag g * bg g)
  have hk : Continuous k := continuous_const.mul
    (a.continuous_toFun.mul b.continuous_toFun)
  have hA (g h : G) : ag (g * h) = ag g + ag h :=
    map_add a (Additive.ofMul g) (Additive.ofMul h)
  have hB (g h : G) : bg (g * h) = bg g + bg h :=
    map_add b (Additive.ofMul g) (Additive.ofMul h)
  have hk₁ : k 1 = 0 := by
    change half * (a (Additive.ofMul 1) * b (Additive.ofMul 1)) = 0
    rw [ofMul_one, map_zero, zero_mul, mul_zero]
  have hkDiff (g h : G) :
      half * (ag g * bg h - bg g * ag h) - ag g * bg h =
        k h - k (g * h) + k g := by
    dsimp only [k]
    rw [hA, hB]
    linear_combination (ag g * bg h) * hhalf
  have hCup (g h : G) : (normalizedCocycle z g h).down = ag g * bg h :=
    normalizedCocycle_cup_down a b g h
  let l : U →ₜ* H2CocycleExtension z :=
    { toFun := fun u => ⟨ULift.up ((θ u).central + k (f u)), f u⟩
      continuous_toFun := by
        rw [continuous_induced_rng]
        have hc : Continuous (fun x : Heisenberg half => x.central) :=
          continuous_of_discreteTopology
        exact (continuous_uliftUp.comp ((hc.comp θ.continuous_toFun).add
          (hk.comp f.continuous_toFun))).prodMk f.continuous_toFun
      map_one' := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change (θ 1).central + k (f 1) = 0
          rw [map_one θ, map_one f, hk₁, add_zero]
          rfl
        · exact f.map_one
      map_mul' u v := by
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change (θ (u * v)).central + k (f (u * v)) =
            (θ u).central + k (f u) + ((θ v).central + k (f v)) +
              (normalizedCocycle z (f u) (f v)).down
          rw [map_mul θ, map_mul f, Heisenberg.central_mul, hfirst, hfirst, hsecond, hsecond,
            hCup]
          linear_combination hkDiff (f u) (f v)
        · exact f.map_mul u v }
  refine ⟨l, rfl, ?_⟩
  intro u hu
  change (θ u).central + k (f u) = (θ u).central
  rw [hu, hk₁, add_zero]

variable [Fact p.Prime]

/-- A continuous lift to the determinant group exists exactly when the actual
continuous character cup class vanishes. -/
theorem exists_heisenbergLift_iff_cup_eq_zero [LocallyCompactSpace G]
    [TopologicalSpace (Heisenberg half)] [DiscreteTopology (Heisenberg half)]
    (hhalf : half + half = 1) (a b : ContinuousH1ZMod (p := p) (G := G)) :
    (∃ f : G →ₜ* Heisenberg half,
      (∀ g, (f g).first = a (Additive.ofMul g)) ∧
      (∀ g, (f g).second = b (Additive.ofMul g))) ↔
      continuousH1CupClassLifted a b = 0 := by
  let z := continuousH1CupHomogeneousTwoCocycleLifted a b
  let ag : G → ZMod p := fun g => a (Additive.ofMul g)
  let bg : G → ZMod p := fun g => b (Additive.ofMul g)
  let q : G → ZMod p := fun g => half * (ag g * bg g)
  have hag : Continuous ag := a.continuous_toFun
  have hbg : Continuous bg := b.continuous_toFun
  have hq : Continuous q := continuous_const.mul (hag.mul hbg)
  have hA : ∀ g h, ag (g * h) = ag g + ag h :=
    fun g h => map_add a (Additive.ofMul g) (Additive.ofMul h)
  have hB : ∀ g h, bg (g * h) = bg g + bg h :=
    fun g h => map_add b (Additive.ofMul g) (Additive.ofMul h)
  have hqDiff (g h : G) :
      half * (ag g * bg h - bg g * ag h) - ag g * bg h =
        q h - q (g * h) + q g := by
    dsimp only [q]
    rw [hA, hB]
    linear_combination (ag g * bg h) * hhalf
  have hCup (g h : G) : (normalizedCocycle z g h).down = ag g * bg h :=
    normalizedCocycle_cup_down a b g h
  change _ ↔ ContinuousCohomology.π (trivialZModPLifted p G) 2 z = 0
  rw [← H2CocycleExtension.exists_section_iff_π_eq_zero z]
  constructor
  · rintro ⟨f, hfA, hfB⟩
    obtain ⟨s, hs, _⟩ := exists_cupCocycleLift_of_heisenbergLift hhalf
      (_root_.ContinuousMonoidHom.id G) a b f hfA hfB
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have hsRight (g : G) : (s g).right = g :=
      congrArg (fun t : G →ₜ* G => t g) hs
    let f : G →ₜ* Heisenberg half :=
      { toFun := fun g => ⟨ag g, bg g, (s g).left.down - q g⟩
        continuous_toFun := by
          have hc : Continuous (fun g => (s g).left) :=
            (continuous_fst.comp
              (H2CocycleExtension.toProdHomeomorph z).continuous).comp s.continuous_toFun
          have hmk : Continuous (fun x : ZMod p × ZMod p × ZMod p =>
              (⟨x.1, x.2.1, x.2.2⟩ : Heisenberg half)) :=
            continuous_of_discreteTopology
          exact hmk.comp (hag.prodMk (hbg.prodMk ((continuous_uliftDown.comp hc).sub hq)))
        map_one' := by
          apply Heisenberg.ext
          · change a (Additive.ofMul (1 : G)) = 0
            rw [ofMul_one, map_zero]
          · change b (Additive.ofMul (1 : G)) = 0
            rw [ofMul_one, map_zero]
          · change (s 1).left.down - half * (ag 1 * bg 1) = 0
            rw [map_one]
            change 0 - half * (a (Additive.ofMul (1 : G)) * b (Additive.ofMul (1 : G))) = 0
            rw [ofMul_one, map_zero, zero_mul, mul_zero, sub_zero]
        map_mul' g h := by
          apply Heisenberg.ext
          · exact hA g h
          · exact hB g h
          · change (s (g * h)).left.down - q (g * h) =
              (s g).left.down - q g + ((s h).left.down - q h) +
                half * (ag g * bg h - bg g * ag h)
            rw [map_mul]
            change (s g).left.down + (s h).left.down +
                (normalizedCocycle z (s g).right (s h).right).down - q (g * h) = _
            rw [hsRight g, hsRight h, hCup]
            linear_combination -(hqDiff g h) }
    exact ⟨f, fun _ => rfl, fun _ => rfl⟩

end JannsenWingberg
