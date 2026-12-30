/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.InitialTameStage
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein

/-! # The neutral unramified character at a factorial stage -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP ClassFormation

universe u

/-- Every positive coefficient reduction of the actual profinite integral
character lifts to its square coefficient and has zero ordinary Bockstein. -/
theorem integralBockstein_zHatReduction_eq_zero (n : ℕ+)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (d : Additive G →ₜ+ ZHat) :
    integralBockstein n ((zHatReduction (n : ℕ) n.pos).comp d) = 0 := by
  apply (exists_integralSquare_characterLift_iff_bockstein_eq_zero n _).mp
  refine ⟨(zHatReduction ((n : ℕ) ^ 2) (pow_pos n.pos _)).comp d, fun g => ?_⟩
  exact zHatReduction_transition n.pos (pow_pos n.pos _)
    (dvd_pow_self (n : ℕ) (by decide)) (d g)

variable (p : ℕ) [Fact p.Prime]

/-- A profinite integral character has a mod-`p` reduction with zero Bockstein. -/
theorem modPBockstein_zHatReduction_eq_zero {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (d : Additive G →ₜ+ ZHat) :
    modPBockstein p ((zHatReduction p (Fact.out : p.Prime).pos).comp d) = 0 := by
  have hp : p.Prime := Fact.out
  apply (exists_modPSquare_characterLift_iff_bockstein_eq_zero p _).mp
  refine ⟨(zHatReduction (p ^ 2) (pow_pos hp.pos _)).comp d, fun g => ?_⟩
  exact zHatReduction_transition hp.pos (pow_pos hp.pos _) (dvd_pow_self p (by decide)) (d g)

/-- The integral unramified degree on a factorial stage marks Frobenius by one, and
its mod-`p` reduction is neutral even after pullback to a locally compact group. -/
theorem TamePresentation.exists_stage_unramifiedDegree_bockstein_eq_zero
    {M : ℕ} (hM : 0 < M) (m : ℕ) :
    let J := TamePresentation.stageKernel p M m
    let f := TamePresentation.frobeniusPeriod M m
    ∃ d : Additive J →ₜ+ ZHat,
      (∀ t : J, zHatMulNat f (d (Additive.ofMul t)) =
        (TamePresentation.degree p (t : TamePresentation.Carrier p)).toAdd) ∧
      (∃ a : J, (a : TamePresentation.Carrier p) = TamePresentation.sigma p ^ f ∧
        d (Additive.ofMul a) = 1) ∧
      ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
        (ρ : G →ₜ* J),
        modPBockstein p (((zHatReduction p (Fact.out : p.Prime).pos).comp d).comp
          ⟨ρ.toMonoidHom.toAdditive, ρ.continuous_toFun⟩) = 0 := by
  intro J f
  obtain ⟨d, hd, a, ha, hda⟩ := TamePresentation.exists_stage_unramifiedDegree p hM m
  let d₀ : Additive J →ₜ+ ZHat := ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
  refine ⟨d₀, hd, ⟨a, ha, congrArg Multiplicative.toAdd hda⟩, ?_⟩
  intro G _ _ _ _ ρ
  exact modPBockstein_zHatReduction_eq_zero p
    (d₀.comp ⟨ρ.toMonoidHom.toAdditive, ρ.continuous_toFun⟩)

end JannsenWingberg
