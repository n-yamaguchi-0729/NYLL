/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.TameKummerEvaluation

/-! # Integral Kummer evaluation over the original finite-extension tame group -/

public section

noncomputable section

open CategoryTheory ClassFieldTheory.Brauer ContinuousCohomology
open ProCGroups ProCGroups.ProC

namespace JannsenWingberg.Arithmetic

universe u

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Mu[" n "]" => separableMuTopRep K n

/-- On a tame section acting trivially on the specified n-th roots, actual
Kummer evaluation is invariant under tame conjugation whenever n divides a power
of the tame residue cardinality. The root, section, and normal subgroup are unchanged. -/
theorem integralKummerEvaluationFunctional_tameSection_conj
    (n q r : ℕ) [NeZero n] (hDiv : n ∣ q ^ r) {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ n) (J : OpenNormalSubgroup (TamePresentation.Carrier q))
    (s : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* Absolute)
    (hAct : ∀ x : (J : Subgroup (TamePresentation.Carrier q)),
      ∀ m : Mu[n], (Mu[n]).ρ (s x) m = m)
    (t : TamePresentation.Carrier q) (a : (J : Subgroup (TamePresentation.Carrier q)))
    (y : continuousCohomology 1 Mu[n]) :
    kummerEvaluationFunctional K n hζ (s (MulAut.conjNormal t a))
      (hAct (MulAut.conjNormal t a)) y =
      kummerEvaluationFunctional K n hζ (s a) (hAct a) y := by
  obtain ⟨z, rfl⟩ := π_surjective (Mu[n]) 1 y
  let c := crossedHomOfCocycle (Mu[n]) z
  let e := separableMuCoordinates K n hζ
  let χ : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* Multiplicative (ZMod n) :=
    { toFun := fun x => Multiplicative.ofAdd (e.symm (c.toFun (s x)))
      map_one' := by
        apply Multiplicative.toAdd.injective
        change e.symm (c.toFun (s 1)) = 0
        rw [map_one, c.map_one, map_zero]
      map_mul' := fun x w => by
        apply Multiplicative.toAdd.injective
        change e.symm (c.toFun (s (x * w))) =
          e.symm (c.toFun (s x)) + e.symm (c.toFun (s w))
        rw [map_mul, c.map_mul, hAct, map_add]
      continuous_toFun := by
        let : DiscreteTopology (Mu[n]) := separableMuTopRep_discrete K n
        exact (continuous_of_discreteTopology : Continuous (fun m : Mu[n] =>
          Multiplicative.ofAdd (e.symm m))).comp (c.continuous_toFun.comp s.continuous_toFun) }
  have hχ (a : Multiplicative (ZMod n)) : a ^ q ^ r = 1 := by
    have hAnn : a ^ n = 1 := by
      apply Multiplicative.toAdd.injective
      exact ZModModule.char_nsmul_eq_zero (n := n) a.toAdd
    obtain ⟨m, hm⟩ := hDiv
    rw [hm, pow_mul, hAnn, one_pow]
  have he := tameCharacter_conjNormal_eq q J χ r hχ t a
  rw [kummerEvaluationFunctional_apply, kummerEvaluationFunctional_apply,
    cohomologyOneEvaluation_π, cohomologyOneEvaluation_π]
  exact congrArg Multiplicative.toAdd he

end JannsenWingberg.Arithmetic
