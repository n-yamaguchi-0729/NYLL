/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.ProP.H2CocycleExtensionLinearLifts
public import Nyll.JannsenWingberg.Cohomology.IntegralCocycleSplitting
public import Nyll.JannsenWingberg.Cohomology.IntegralCupAlternating

/-! # The sign of the continuous character cup -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle

universe u

/-- The product of two character values splits the extension for the sum of the two
oppositely ordered cup cochains. Consequently the actual cup classes differ by a sign. -/
theorem continuousH1CupClassLifted_eq_neg_swap
    {p : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (a b : ContinuousH1ZMod (p := p) (G := G)) :
    continuousH1CupClassLifted a b = -continuousH1CupClassLifted b a := by
  let z := continuousH1CupHomogeneousTwoCocycleLifted a b +
    continuousH1CupHomogeneousTwoCocycleLifted b a
  let k : C(G, A p) := ⟨fun g => ULift.up (a (Additive.ofMul g) * b (Additive.ofMul g)),
    continuous_uliftUp.comp (a.continuous_toFun.mul b.continuous_toFun)⟩
  let s : G →ₜ* H2CocycleExtension z :=
    { toMonoidHom := MonoidHom.mk' (fun g => ⟨k g, g⟩) (by
        intro g h
        apply H2CocycleExtension.ext
        · apply ULift.ext
          change a (Additive.ofMul (g * h)) * b (Additive.ofMul (g * h)) =
            a (Additive.ofMul g) * b (Additive.ofMul g) +
              a (Additive.ofMul h) * b (Additive.ofMul h) + (normalizedCocycle z g h).down
          simp only [z, normalizedCocycle_add]
          change _ = _ +
            ((normalizedCocycle (continuousH1CupHomogeneousTwoCocycleLifted a b) g h).down +
              (normalizedCocycle (continuousH1CupHomogeneousTwoCocycleLifted b a) g h).down)
          rw [integralNormalizedCocycle_cup_down, integralNormalizedCocycle_cup_down,
            ofMul_mul, map_add, map_add]
          ring
        · rfl)
      continuous_toFun :=
        (H2CocycleExtension.toProdHomeomorph z).symm.continuous.comp
          (k.continuous.prodMk continuous_id) }
  have hz := (exists_integralCocycleSection_iff_class_eq_zero z).mp
    ⟨s, ContinuousMonoidHom.ext fun _ => rfl⟩
  apply eq_neg_iff_add_eq_zero.mpr
  simp only [z, map_add] at hz
  exact hz

end JannsenWingberg
