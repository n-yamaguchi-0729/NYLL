/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CupCoefficientComparison
public import Nyll.ClassFieldTheory.Algebra.Brauer.FiniteRepresentative
public import Nyll.GaloisCohomology.Topology.ContinuousH1CocycleSurjectivity
public import Mathlib.Tactic.Abel

/-! # Actual continuous characters with an arbitrary cyclic coefficient -/

@[expose] public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology TopRep

namespace JannsenWingberg.Arithmetic

universe u

variable (n : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "Z" => trivialIntegralZModPLifted n G

/-- The existing integral class construction is additive for every cyclic
coefficient. No primality assumption is used. -/
theorem integralCharacterClass_add
    (a b : ContinuousH1ZMod (p := n) (G := G)) :
    integralCharacterClass (a + b) = integralCharacterClass a + integralCharacterClass b := by
  let q := (π Z 1).hom.toLinearMap.toAddMonoidHom
  change q (characterCrossedHom (a + b)).toCocycle =
    q (characterCrossedHom a).toCocycle + q (characterCrossedHom b).toCocycle
  rw [← map_add q]
  apply congrArg q
  apply cochain_cocycle_injective Z 1
  let i := ((homogeneousCochains Z).iCycles 1).hom.toLinearMap.toAddMonoidHom
  change i (characterCrossedHom (a + b)).toCocycle =
    i ((characterCrossedHom a).toCocycle + (characterCrossedHom b).toCocycle)
  rw [map_add i]
  change (homogeneousCochains Z).iCycles 1 (characterCrossedHom (a + b)).toCocycle =
    (homogeneousCochains Z).iCycles 1 (characterCrossedHom a).toCocycle +
      (homogeneousCochains Z).iCycles 1 (characterCrossedHom b).toCocycle
  rw [CrossedHom.iCycles_toCocycle, CrossedHom.iCycles_toCocycle,
    CrossedHom.iCycles_toCocycle]
  apply Subtype.ext
  ext g h
  apply ULift.ext
  change (a (Additive.ofMul h) + b (Additive.ofMul h)) -
      (a (Additive.ofMul g) + b (Additive.ofMul g)) =
    (a (Additive.ofMul h) - a (Additive.ofMul g)) +
      (b (Additive.ofMul h) - b (Additive.ofMul g))
  abel

/-- Every degree-one class with the same trivial integral cyclic coefficient
comes from one original continuous character. -/
theorem integralCharacterClass_bijective :
    Function.Bijective (integralCharacterClass (p := n) (G := G)) := by
  let : DiscreteTopology Z := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod n)))
  let f : ContinuousH1ZMod (p := n) (G := G) →+ continuousCohomology 1 Z :=
    AddMonoidHom.mk' integralCharacterClass (integralCharacterClass_add n G)
  constructor
  · intro a b h
    have hz : integralCharacterClass (a - b) = 0 := by
      change f (a - b) = 0
      rw [map_sub f]
      exact sub_eq_zero.mpr h
    have hsub : a - b = 0 := by
      by_contra hne
      exact integralCharacterClass_ne_zero hne hz
    exact sub_eq_zero.mp hsub
  · intro y
    obtain ⟨z, rfl⟩ := π_surjective Z 1 y
    let c := crossedHomOfCocycle Z z
    let a : ContinuousH1ZMod (p := n) (G := G) :=
      { toFun := fun g => (c.toFun g.toMul).down
        map_zero' := congrArg ULift.down c.map_one
        map_add' := fun g h => by
          have hc : c.toFun (g.toMul * h.toMul) = c.toFun g.toMul + c.toFun h.toMul :=
            c.map_mul g.toMul h.toMul
          exact congrArg ULift.down hc
        continuous_toFun := (continuous_of_discreteTopology :
          Continuous (fun x : Z => (show ULift.{u} (ZMod n) from x).down)).comp
            c.continuous_toFun }
    refine ⟨a, ?_⟩
    change π Z 1 (characterCrossedHom a).toCocycle = π Z 1 z
    apply congrArg (π Z 1)
    apply cochain_cocycle_injective Z 1
    rw [CrossedHom.iCycles_toCocycle]
    apply Subtype.ext
    ext g h
    rw [CrossedHom.homogeneous_apply, homogeneous_oneCocycle_eq_difference]
    rfl

/-- The normalized integral class map as an equivalence, at any exponent. -/
noncomputable def integralCharacterClassAddEquiv :
    ContinuousH1ZMod (p := n) (G := G) ≃+ continuousCohomology 1 Z :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' integralCharacterClass (integralCharacterClass_add n G))
    (integralCharacterClass_bijective n G)

theorem integralCharacterClassAddEquiv_apply (c : ContinuousH1ZMod (p := n) (G := G)) :
    integralCharacterClassAddEquiv n G c = integralCharacterClass c := rfl

end JannsenWingberg.Arithmetic
