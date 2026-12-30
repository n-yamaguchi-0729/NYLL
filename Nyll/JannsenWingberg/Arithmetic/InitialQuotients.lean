/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedCharacterDimension
public import Nyll.JannsenWingberg.Arithmetic.PadicOpenCharacterFiniteness
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterCount
public import Nyll.JannsenWingberg.Lifting.FirstLayerFiniteness
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.Group.Units

/-! # The finite initial quotients over a tame level -/

public section

namespace JannsenWingberg

open ClassFieldTower.ProP
open ProCGroups ProCGroups.ProC

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p

/-- The first model quotient over a compatible tame level is finite. Its kernel is
the original closed power–commutator subgroup of the tame preimage. -/
theorem Model.exists_openNormal_firstModelLayer (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hχσ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1) :
    let D := markedPreimage (Model.tameProjection p h) J
    ∃ E : OpenNormalSubgroup (Model.Carrier p h), (E : Subgroup (Model.Carrier p h)) =
      (closedPowerCommutator p D.toSubgroup).map D.toSubgroup.subtype := by
  intro D
  have hCard : Nat.card (D →ₜ* Multiplicative (ZMod p)) = p ^ (J.toSubgroup.index + 2) :=
    Model.card_openTamePreimage_characters p hp h J χ hχσ hχτ hh
  let : Finite (D →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hCard ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Finite (ContinuousH1ZMod (p := p) (G := D.toSubgroup)) :=
    Finite.of_equiv _ (h1CharacterEquiv (p := p) (G := D.toSubgroup)).symm
  exact exists_openNormal_closedPowerCommutator_of_finite_continuousH1 p D

namespace Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ArithmeticTame CyclotomicMarking

local notation "Ω" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ω/ℚ_[p])
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] Ω)

local instance initialGaloisIsTopologicalGroup : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp ℚ_[p] Ω))

local instance initialGaloisCompactSpace : CompactSpace Gp :=
  inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp ℚ_[p] Ω))

local instance : T2Space Gp :=
  inferInstanceAs (T2Space (InfiniteGalois.profiniteGalGrp ℚ_[p] Ω))

local instance : TotallyDisconnectedSpace Gp :=
  inferInstanceAs (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp ℚ_[p] Ω))

/-- The first arithmetic quotient above a tame level in the cyclotomic kernel is finite. -/
theorem exists_openNormal_firstArithmeticLayer (Q : Ideal B) [Q.IsMaximal]
    (e : T ≃ₜ* PadicTameQuotient p Q) {ζ : Ω} (hζ : IsPrimitiveRoot ζ p)
    (J : OpenNormalSubgroup T) (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.ofClass e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.ofClass e.symm).comp (padicTameProjection p Q)
    let D := markedPreimage π J
    ∃ E : OpenNormalSubgroup Gp, (E : Subgroup Gp) =
      (closedPowerCommutator p D.toSubgroup).map D.toSubgroup.subtype := by
  intro π D
  have hCard : Nat.card (D →ₜ* Multiplicative (ZMod p)) = p ^ (J.toSubgroup.index + 2) :=
    card_markedPreimageCharacters p Q e hζ J hJ
  let : Finite (D →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hCard ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let : Finite (ContinuousH1ZMod (p := p) (G := D.toSubgroup)) :=
    Finite.of_equiv _ (h1CharacterEquiv (p := p) (G := D.toSubgroup)).symm
  exact exists_openNormal_closedPowerCommutator_of_finite_continuousH1 p D

open LocalFieldTheory

universe u v

/-- Every actual open tame preimage has finite characters. Its literal closed
power-commutator subgroup is therefore open and normal in the original
absolute Galois group. -/
theorem exists_openNormal_firstPadicLayer
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {T₀ : Type v} [Group T₀] [TopologicalSpace T₀]
    (π : Gal(SeparableClosure K/K) →ₜ* T₀)
    (J : OpenNormalSubgroup T₀) :
    let D := markedPreimage π J
    ∃ F : OpenNormalSubgroup Gal(SeparableClosure K/K),
      (F : Subgroup Gal(SeparableClosure K/K)) =
        (closedPowerCommutator p D.toSubgroup).map D.toSubgroup.subtype := by
  intro D
  let : IsTopologicalGroup Gal(SeparableClosure K/K) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : CompactSpace Gal(SeparableClosure K/K) :=
    inferInstanceAs (CompactSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : T2Space Gal(SeparableClosure K/K) :=
    inferInstanceAs (T2Space (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : TotallyDisconnectedSpace Gal(SeparableClosure K/K) :=
    inferInstanceAs
      (TotallyDisconnectedSpace (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : Finite (ContinuousH1ZMod (p := p) (G := D.toSubgroup)) :=
    finite_padicOpenH1 p K D.toOpenSubgroup
  exact exists_openNormal_closedPowerCommutator_of_finite_continuousH1 p D

end Arithmetic

end JannsenWingberg
