/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralPerfectCup
public import Nyll.JannsenWingberg.Arithmetic.MarkedPerfectCup
public import Nyll.JannsenWingberg.Cohomology.IntegralCupAlternating
public import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProductRestriction

/-! # The integral perfect cup through the supplied actual group equivalence -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP LocalFieldTheory
open scoped ValuativeRel

noncomputable section

universe u

attribute [local instance] continuousH1ZModModule
attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (n : ℕ+)
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "q" => (n : ℕ)
local notation "Γ" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := q) (G := G)
local notation "HK" => ContinuousH1ZMod (p := q) (G := Γ)

/-- The specified root trace and the supplied group equivalence give a perfect
alternating form on the original character module at every odd exponent.
The conclusion retains the actual degree-two restriction of that equivalence. -/
theorem exists_perfectIntegralCup_of_groupEquiv (hn : (q : K) ≠ 0) (hOdd : Odd q)
    {ζ : K} (hζ : IsPrimitiveRoot ζ q) (e : Γ ≃ₜ* G) :
    let tr := (continuousCohomologyZModPLiftedLinearEquiv (p := q) e 2).toAddEquiv.trans
      (integralH2TraceAtPrimitiveRoot K n hn hζ)
    ∃ b : H ≃ₗ[ZMod q] (H →ₗ[ZMod q] ZMod q),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := q) (G := G) x y)) ∧
        ∀ x, b x x = 0 := by
  intro tr
  let f := ContinuousMonoidHom.ofClass e
  let eH : H ≃ₗ[ZMod q] HK := h1RestrictionEquiv e.symm
  let e₂ := continuousCohomologyZModPLiftedLinearEquiv (p := q) e 2
  let trK := integralH2TraceAtPrimitiveRoot K n hn hζ
  obtain ⟨bK, hbK⟩ := exists_perfectIntegralCharacterCup K n hn hζ
  let dual : (HK →ₗ[ZMod q] ZMod q) ≃ₗ[ZMod q] (H →ₗ[ZMod q] ZMod q) :=
    LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl (ZMod q) (ZMod q))
  let b := eH.trans (bK.trans dual)
  refine ⟨b, ?_, fun x => ?_⟩
  · intro x y
    have hCup := continuousCohomologyZModPMapLifted_continuousH1Cup (p := q) f x y
    change e₂ (continuousH1CupProductLifted (p := q) (G := G) x y) =
      continuousH1CupProductLifted (p := q) (G := Γ) (eH x) (eH y) at hCup
    change bK (eH x) (eH y) =
      trK (e₂ (continuousH1CupProductLifted (p := q) (G := G) x y))
    rw [hCup]
    exact hbK (eH x) (eH y)
  · change bK (eH x) (eH x) = 0
    exact (hbK (eH x) (eH x)).trans
      ((congrArg trK (integralCharacter_selfCup_eq_zero hOdd (eH x))).trans (map_zero trK))

end
end JannsenWingberg.Arithmetic
