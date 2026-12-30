/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralCharacterEquiv
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.FiniteCoefficientEuler
public import Nyll.GaloisCohomology.Topology.ContinuousShapiro
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Finite characters on the original open absolute subgroup -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory.Brauer ClassFieldTower.ProP ClassFieldTower.Cohomology LocalFieldTheory

attribute [local instance] continuousH1ZModModule

universe u

/-- Every original open absolute subgroup has finite mod-p characters.
The actual continuous coinduced coefficient is finite; local cohomological
finiteness and the original Shapiro restriction give the assertion on that
same subgroup, without choosing another local field or a primitive root. -/
theorem finite_padicOpenH1
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) :
    Finite (ContinuousH1ZMod (p := p) (G := U)) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : CompactSpace Gal(SeparableClosure K/K) :=
    inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let A := trivialIntegralZModPLifted p U.toSubgroup
  let : Finite A := inferInstanceAs (Finite (ULift.{u} (ZMod p)))
  let : DiscreteTopology A := inferInstanceAs (DiscreteTopology (ULift.{u} (ZMod p)))
  have hA : Continuous (fun ga : U.toSubgroup × A => A.ρ ga.1 ga.2) :=
    continuous_snd
  let B := TopRep.openCoinduced U A
  let : Finite B := TopRep.openCoinduced_finite U A hA
  let : DiscreteTopology B := TopRep.openCoinduced_discrete U A hA
  have hB : Continuous (fun ga : Gal(SeparableClosure K/K) × B => B.ρ ga.1 ga.2) :=
    TopRep.openCoinduced_action_continuous U A hA
  let : Finite (continuousCohomology 1 B) :=
    finite_localIntegralCohomology_lt_three K B hB 1 (by decide)
  let : Finite (continuousCohomology 1 A) :=
    Finite.of_surjective (ContinuousCohomology.openShapiroRestriction U A 1)
      (ContinuousCohomology.openShapiroRestriction_surjective U A 1)
  let eH := integralCharacterClassAddEquiv p U.toSubgroup
  exact Finite.of_injective eH eH.injective

end JannsenWingberg.Arithmetic
