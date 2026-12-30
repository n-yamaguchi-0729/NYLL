/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.FiniteCoefficientCount
public import Nyll.JannsenWingberg.Arithmetic.PadicLocalParameters
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.MixedCharacteristicStructure.DeepPrincipalUnits
public import Mathlib.Algebra.CharP.Algebra
public import Nyll.JannsenWingberg.Lifting.SplitCrossedHom
public import Mathlib.FieldTheory.Galois.Profinite
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoefficientHom
public import Nyll.JannsenWingberg.Tame.TameCrossedHomTransport
public import Nyll.JannsenWingberg.Tame.TamePresentation

/-! # Finite coefficient counts with the original p-adic degree -/

public section

open CategoryTheory ClassFieldTheory.Brauer ContinuousCohomology LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField

namespace JannsenWingberg.Arithmetic

universe u

/-- The actual crossed-homomorphism count retains the degree of the original
p-adic algebra and the action on the original absolute Galois group. -/
theorem card_padicFiniteExtensionCrossedHom_prime
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [a : Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (A : TopRep.{u} ℤ Gal(SeparableClosure K/K)) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : Gal(SeparableClosure K/K) × A => A.ρ ga.1 ga.2))
    (hpA : ∀ x : A, p • x = 0) :
    Nat.card (CrossedHom A) = Nat.card A ^ (@Module.finrank ℚ_[p] K _ _ a.toModule + 1) *
      Nat.card (A ⟶ separableMuTopRep K p) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let v := localIntegerValuation K
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
  let q := F.residueCharacteristic
  let d := Module.finrank ℚ_[q] K
  have hParameters : q = p ∧ d = @Module.finrank ℚ_[p] K _ _ a.toModule :=
    padicFiniteExtension_localParameters p K
  have hqA : ∀ x : A, q • x = 0 := by
    rw [hParameters.1]
    exact hpA
  have hCount := card_localCrossedHom_prime K A hA hqA
  change Nat.card (CrossedHom A) = Nat.card A ^ (d + 1) *
    Nat.card (A ⟶ separableMuTopRep K q) at hCount
  rw [hParameters.2, hParameters.1] at hCount
  exact hCount

/-- The actual finite-extension crossed-homomorphism count makes the set of
maps into each finite elementary p-coefficient finite. This uses the same
original Galois action and its actual finite Kummer coefficient. -/
theorem finite_padicFiniteExtensionCrossedHom
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (A : TopRep.{u} ℤ Gal(SeparableClosure K/K)) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : Gal(SeparableClosure K/K) × A => A.ρ ga.1 ga.2))
    (hpA : ∀ x : A, p • x = 0) : Finite (CrossedHom A) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hp : p.Prime := Fact.out
  let n : ℕ+ := ⟨p, hp.pos⟩
  let M := separableMuTopRep K n
  let : Module ℤ A := A.hV2
  let : Module ℤ M := M.hV2
  let : Finite M := separableMuTopRep_finite K n (Nat.cast_ne_zero.mpr hp.ne_zero)
  let : Finite (A ⟶ M) := by
    apply Finite.of_injective (fun u : A ⟶ M => (u : A → M))
    intro u v h
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext (π₁ := A.ρ) (π₂ := M.ρ)
    apply ContinuousLinearMap.ext
    intro x
    exact congrFun h x
  apply Nat.finite_of_card_ne_zero
  rw [card_padicFiniteExtensionCrossedHom_prime p K A hA hpA]
  exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') (show Nat.card (A ⟶ M) ≠ 0 from
    Nat.card_pos.ne')

/-- Splitting the same absolute-group projection and removing the actual tame
crossed-Hom factor leaves one coefficient factor for each original p-adic degree. -/
theorem card_padicFiniteExtensionSplitWildHom_prime
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [a : Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    {T : Type u} [Group T] [TopologicalSpace T]
    (π : Gal(SeparableClosure K/K) →ₜ* T) (s : T →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T)
    (A : TopRep.{u} ℤ T) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2)) (hpA : ∀ x : A, p • x = 0)
    (htame : Nat.card (CrossedHom A) = Nat.card A) :
    let B := TopRep.res π.toMonoidHom A
    Nat.card {f : π.toMonoidHom.ker →ₜ* Multiplicative A //
      ∀ t : T, ∀ x : π.toMonoidHom.ker,
        (f (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (f x).toAdd} =
      Nat.card A ^ (@Module.finrank ℚ_[p] K _ _ a.toModule) *
        Nat.card (B ⟶ separableMuTopRep K p) := by
  intro B
  let : IsTopologicalGroup (Gal(SeparableClosure K/K)) :=
    inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))
  let : Finite B := inferInstanceAs (Finite A)
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology A)
  have hB : Continuous (fun ga : Gal(SeparableClosure K/K) × B => B.ρ ga.1 ga.2) :=
    hA.comp (π.continuous_toFun.prodMap (continuous_id : Continuous (id : A → A)))
  have h := card_padicFiniteExtensionCrossedHom_prime p K B hB (fun b => hpA b)
  have he := Nat.card_congr (splitCrossedHomEquiv π s hs A)
  change Nat.card (CrossedHom B) = _ at he
  rw [Nat.card_prod, htame, h] at he
  have hcard : Nat.card B = Nat.card A := rfl
  rw [hcard] at he
  have hpos : 0 < Nat.card A := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← he, pow_succ]
  ac_rfl

/-- On the original absolute-group projection to its specified full tame
quotient, the actual tame count and Kummer coordinates supply the n-regular
Hom count. The coefficient action and primitive-root character are the caller's. -/
theorem card_padicFiniteExtensionTameKernelHom_prime
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [a : Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (q : ℕ) (hpq : p ∣ q) {T : Type u} [Group T] [TopologicalSpace T]
    (eT : TamePresentation.Carrier q ≃ₜ* T)
    (π : Gal(SeparableClosure K/K) →ₜ* T) (s : T →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p) (χ : T →ₜ* (ZMod p)ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g)
    (A : TopRep.{u} ℤ T) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2)) (hpA : ∀ x : A, p • x = 0) :
    Nat.card {f : π.toMonoidHom.ker →ₜ* Multiplicative A //
      ∀ t : T, ∀ x : π.toMonoidHom.ker,
        (f (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (f x).toAdd} =
      Nat.card A ^ (@Module.finrank ℚ_[p] K _ _ a.toModule) *
        Nat.card {f : A →+ ZMod p //
          ∀ t : T, ∀ x : A, f (A.ρ t x) = (χ t : ZMod p) * f x} := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hπ : Function.Surjective π := fun t => ⟨s t, DFunLike.congr_fun hs t⟩
  have hTame := TamePresentation.card_tameCrossedHom_of_continuousEquiv p q hpq eT A hA hpA
  have hWild := card_padicFiniteExtensionSplitWildHom_prime p K π s hs A hA hpA hTame
  have hMu := card_separableKummerHom_eq_cyclotomic K p π hπ A hζ χ hχ
  exact hWild.trans (congrArg
    (fun m => Nat.card A ^ (@Module.finrank ℚ_[p] K _ _ a.toModule) * m) hMu)

end JannsenWingberg.Arithmetic
