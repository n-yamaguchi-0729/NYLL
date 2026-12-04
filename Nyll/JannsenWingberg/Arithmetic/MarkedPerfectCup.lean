/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PerfectCup
import Nyll.JannsenWingberg.Arithmetic.CofinalCharacterDimension
import Nyll.GaloisCohomology.ProP.PresentationQuotientEquiv

/-! # The perfect cup on actual arithmetic tame preimages -/

public section

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open LocalFieldTheory SchemeTheory EtaleFundamentalGroups.Inertia
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

noncomputable section

universe u

attribute [local instance] ClassFieldTower.ProP.continuousH1ZModModule

/-- Transport continuous residue-valued characters along an equivalence of topological groups. -/
@[expose] def h1RestrictionEquiv {p : ℕ} {A B : Type u}
    [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (e : A ≃ₜ* B) :
    ContinuousH1ZMod (p := p) (G := A) ≃ₗ[ZMod p] ContinuousH1ZMod (p := p) (G := B) :=
  LinearEquiv.ofLinearMap (continuousH1ZModRestriction (p := p) e.symm)
    (continuousH1ZModRestriction (p := p) e)
    (by
      ext c x
      change c (Additive.ofMul (e (e.symm x.toMul))) = c x
      exact congrArg (fun g => c (Additive.ofMul g)) (e.apply_symm_apply x.toMul))
    (by
      ext c x
      change c (Additive.ofMul (e.symm (e x.toMul))) = c x
      exact congrArg (fun g => c (Additive.ofMul g)) (e.symm_apply_apply x.toMul))

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "Ap" => ℤ_[p]
local notation "R" => CommAlgCat.carrier (normalizationCommAlgCat Ap Ωp)
local notation "T" => TamePresentation.Carrier p

local instance : IsTopologicalGroup Gp :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp Kp Ωp))

local instance (U : OpenSubgroup Gp) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

local instance (U : OpenNormalSubgroup Gp) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toOpenSubgroup)

private theorem exists_perfectCup_of_localAbsolute (hp2 : p ≠ 2)
    (E : Type u) [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] {ζE : E} (hζE : IsPrimitiveRoot ζE p)
    {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Finite (ContinuousH1ZMod (p := p) (G := A))]
    (eA : A ≃ₜ* Field.absoluteGaloisGroup E) :
    let H := ContinuousH1ZMod (p := p) (G := A)
    ∃ (tr : continuousCohomologyZModPLifted p A 2 ≃+ ZMod p)
      (b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p)),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := A) x y)) ∧
      ∀ x, b x x = 0 := by
  intro H
  have hp : p.Prime := Fact.out
  let ΓE := Gal(SeparableClosure E/E)
  let : IsTopologicalGroup ΓE :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp E (SeparableClosure E)))
  let e : A ≃ₜ* ΓE :=
    eA.trans (KummerTheory.absoluteGaloisClosureEquiv E (SeparableClosure E)).symm
  let HE := ContinuousH1ZMod (p := p) (G := ΓE)
  let eH : H ≃ₗ[ZMod p] HE := h1RestrictionEquiv e
  let e2 := continuousCohomologyZModPLiftedLinearEquiv (p := p) e.symm 2
  let : Finite HE := Finite.of_equiv H eH.toEquiv
  let : FiniteDimensional (ZMod p) HE := Module.Finite.of_finite
  have hpE : (p : E) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨bE, hbE, haE⟩ := exists_perfectAlternatingCharacterCup E p hp2 hpE hζE
  let tr := e2.toAddEquiv.trans (modPH2TraceAtPrimitiveRoot E p hpE hζE)
  let dual : (HE →ₗ[ZMod p] ZMod p) ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p) :=
    LinearEquiv.arrowCongr eH.symm (LinearEquiv.refl (ZMod p) (ZMod p))
  let b := eH.trans (bE.trans dual)
  refine ⟨tr, b, ?_, fun x => ?_⟩
  · intro x y
    change bE (eH x) (eH y) = _
    have hCup := continuousCohomologyZModPMapLifted_continuousH1Cup
      (p := p) (ContinuousMonoidHom.toContinuousMonoidHom e.symm) x y
    change e2 (continuousH1CupProductLifted (p := p) (G := A) x y) =
      continuousH1CupProductLifted (p := p) (G := ΓE) (eH x) (eH y) at hCup
    change bE (eH x) (eH y) = modPH2TraceAtPrimitiveRoot E p hpE hζE
      (e2 (continuousH1CupProductLifted (p := p) (G := A) x y))
    rw [hCup]
    exact hbE (eH x) (eH y)
  · change bE (eH x) (eH x) = 0
    exact haE (eH x)

/-- The actual cup on an open subgroup fixing a primitive root becomes perfect and
alternating after transport of the local Kummer trace from its finite fixed field. -/
theorem exists_padic_openPerfectCup (hp2 : p ≠ 2) (U : OpenSubgroup Gp)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (hFixed : ∀ g : U, (g : Gp) ζ = ζ) :
    let H := ContinuousH1ZMod (p := p) (G := U)
    ∃ (tr : continuousCohomologyZModPLifted p U 2 ≃+ ZMod p)
      (b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p)),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := U) x y)) ∧
      ∀ x, b x x = 0 := by
  intro H
  have hp : p.Prime := Fact.out
  obtain ⟨E, hFinite, _, _, ⟨ζE, hζE⟩, ⟨eA⟩⟩ :=
    exists_open_fixedField_of_fixed_primitiveRoot Kp U hp.pos hζ hFixed
  let : FiniteDimensional Kp E := hFinite
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
  have hCard := card_openCharacters_of_fixed_primitiveRoot p U hζ hFixed
  let : Finite (U →ₜ* Multiplicative (ZMod p)) :=
    Nat.finite_of_card_ne_zero (hCard.symm ▸ pow_ne_zero _ hp.ne_zero)
  let : Finite H := Finite.of_injective h1CharacterEquiv h1CharacterEquiv.injective
  exact exists_perfectCup_of_localAbsolute p hp2 E ((mem_primitiveRoots hp.pos).mp hζE) eA

/-- The marked arithmetic preimage in the cyclotomic kernel carries a perfect
alternating scalarization of its actual mod-`p` cup. -/
theorem exists_padic_markedPerfectCup (hp2 : p ≠ 2) (Q : Ideal R) [Q.IsMaximal]
    (e : T ≃ₜ* PadicTameQuotient p Q) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p)
    (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    let Γ := (markedPreimage π J : Subgroup Gp)
    let H := ContinuousH1ZMod (p := p) (G := Γ)
    ∃ (tr : continuousCohomologyZModPLifted p Γ 2 ≃+ ZMod p)
      (b : H ≃ₗ[ZMod p] (H →ₗ[ZMod p] ZMod p)),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := p) (G := Γ) x y)) ∧
      ∀ x, b x x = 0 := by
  intro π Γ H
  let U := (markedPreimage π J).toOpenSubgroup
  have hFixed (g : U) : (g : Gp) ζ = ζ := by
    have hg : π (g : Gp) ∈ J.toSubgroup := g.2
    have hχ := MonoidHom.mem_ker.mp (hJ hg)
    change padicTameModCyclotomicCharacter Q hζ
      (e (e.symm (padicTameProjection p Q g.1))) = 1 at hχ
    rw [e.apply_symm_apply, padicTameModCyclotomicCharacter_projection Q hζ] at hχ
    rw [padicModCyclotomicCharacter_spec hζ, hχ, Units.val_one,
      ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]
  exact exists_padic_openPerfectCup p hp2 U hζ hFixed

end

end JannsenWingberg.Arithmetic
