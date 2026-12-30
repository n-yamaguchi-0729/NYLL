/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalEulerCharacteristic
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalTatePerfectness
public import Nyll.JannsenWingberg.Lifting.LiftingBound
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking
import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates
import Nyll.JannsenWingberg.Lifting.SplitCrossedHom
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Basis
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedValue
import Nyll.ValuedFieldTheory.LocalField.Padic.UnitDecomposition

/-! # Exact local counts for finite prime coefficients -/

public section

noncomputable section

open CategoryTheory ClassFieldTheory.Brauer ContinuousCohomology LocalFieldTheory TopRep
open LocalFieldTheory.DiscreteValuationField LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel WithZero

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

section Dual

variable {G : Type u} [Group G] (A M : TopRep.{u} ℤ G) [DiscreteTopology A]

private def invariantDualEquivHom :
    let D := discreteLinearDual A M
    let : Module ℤ D := D.hV2
    D.ρ.invariants ≃ (A ⟶ M) := by
  intro D instD
  let : Module ℤ A := A.hV2
  let : Module ℤ M := M.hV2
  exact
    { toFun := fun l => ConcreteCategory.ofHom (C := TopRep ℤ G)
        { toLinearMap := discreteLinearDualMap A M l.val
          cont := continuous_of_discreteTopology
          isIntertwining' := fun g => by
            apply ContinuousLinearMap.ext
            intro a
            have he := discreteLinearDualEvaluation_equivariant A M g a l.val
            rw [l.property g] at he
            exact he }
      invFun := fun f => ⟨f.hom.toContinuousLinearMap.toLinearMap, fun g => by
        apply LinearMap.ext
        intro a
        let l : discreteLinearDual A M := f.hom.toContinuousLinearMap.toLinearMap
        have haction := discreteLinearDual_action A M g l a
        change discreteLinearDualMap A M ((discreteLinearDual A M).ρ g l) a = f a
        rw [haction]
        change M.ρ g (f (A.ρ g⁻¹ a)) = f a
        rw [← f.hom.isIntertwining]
        have he := congrArg (fun k : A →L[ℤ] A => k a) (map_mul A.ρ g g⁻¹).symm
        rw [mul_inv_cancel, map_one] at he
        exact congrArg (fun x : A => f x) he⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun f => by
        apply TopRep.hom_ext
        apply ContIntertwiningMap.ext (π₁ := A.ρ) (π₂ := M.ρ)
        apply ContinuousLinearMap.ext
        intro a
        rfl }

end Dual

section LocalField

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

local notation "Γabs" => Gal(SeparableClosure K/K)

private theorem card_vectorSpaceDual {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Finite V] : Nat.card (V →ₗ[k] k) = Nat.card V := by
  let : Module.Finite k V := Module.Finite.of_finite
  let b := Module.finBasis k V
  exact Nat.card_congr (b.dualBasis.equivFun.toEquiv.trans b.equivFun.symm.toEquiv)

private theorem card_addHom_zmod_of_annihilated (p : ℕ) [Fact p.Prime]
    (V : Type u) [AddCommGroup V] [Finite V] (hV : ∀ v : V, p • v = 0) :
    Nat.card (V →+ ZMod p) = Nat.card V := by
  let scalar : Module (ZMod p) V := AddCommGroup.zmodModule hV
  let : Module (ZMod p) V := scalar
  let e : (V →+ ZMod p) ≃ (V →ₗ[ZMod p] ZMod p) :=
    (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
  exact (Nat.card_congr e).trans (@card_vectorSpaceDual (ZMod p) V _ _ scalar _)

/-- For a finite coefficient killed by a prime, the actual degree-two cohomology
has the cardinality of the equivariant maps into the roots of unity of that order. -/
theorem card_localH2_eq_card_kummerHom (p : ℕ) [Fact p.Prime]
    (A : TopRep.{u} ℤ Γabs) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : Γabs × A => A.ρ ga.1 ga.2)) (hpA : ∀ a : A, p • a = 0) :
    Nat.card (continuousCohomology 2 A) = Nat.card (A ⟶ separableMuTopRep K p) := by
  have hp : p.Prime := Fact.out
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hn : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let M := separableMuTopRep K n
  let D := discreteLinearDual A M
  let V := continuousCohomology 0 D
  let : Finite M := separableMuTopRep_finite K n hn
  let : Finite D := discreteLinearDual_finite A M
  let : Module ℤ D := D.hV2
  let e₀ : V ≃ D.ρ.invariants := Equiv.ofBijective (zeroIso D).hom
    (ConcreteCategory.bijective_of_isIso (zeroIso D).hom)
  let : Finite V := Finite.of_injective e₀ e₀.injective
  have hpV : ∀ v : V, p • v = 0 :=
    nsmul_continuousCohomology_eq_zero_of_coefficients D n
      (separableMu_dual_nsmul_eq_zero K n A) 0
  have hT := (localTatePairingAdjoints_bijective K n A hn hA hpA).2.2
  let eT : continuousCohomology 2 A ≃ (V →+ ZMod p) :=
    Equiv.ofBijective (localTatePairingTwoAdjoint K n A hn) hT
  exact (Nat.card_congr eT).trans ((card_addHom_zmod_of_annihilated p V hpV).trans
    (Nat.card_congr (e₀.trans (invariantDualEquivHom A M))))

/-- The exact number of continuous crossed homomorphisms into a finite
residue-characteristic coefficient over a characteristic-zero local field. -/
theorem card_localCrossedHom_prime (A : TopRep.{u} ℤ Γabs) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : Γabs × A => A.ρ ga.1 ga.2)) :
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    let p := F.residueCharacteristic
    (∀ a : A, p • a = 0) →
      Nat.card (CrossedHom A) = Nat.card A ^ (Module.finrank ℚ_[p] K + 1) *
        Nat.card (A ⟶ separableMuTopRep K p) := by
  intro v F context p hpA
  let : Fact p.Prime := ⟨F.residueCharacteristic_prime⟩
  let d := Module.finrank ℚ_[p] K
  let : Module ℤ A := A.hV2
  have hEuler := card_localH1 K A hA
  change Nat.card (continuousCohomology 1 A) = Nat.card (continuousCohomology 0 A) *
    Nat.card (continuousCohomology 2 A) * p ^ (d * padicValNat p (Nat.card A)) at hEuler
  let modA : Module (ZMod p) A := AddCommGroup.zmodModule hpA
  let finiteA : Module.Finite (ZMod p) A := Module.Finite.of_finite
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) A _ _ modA finiteA
  rw [Nat.card_zmod] at hcard
  have hweight : p ^ (d * padicValNat p (Nat.card A)) = Nat.card A ^ d := by
    rw [hcard, Nat.padicValNat_def, Nat.multiplicity_prime_pow, ← pow_mul, Nat.mul_comm d]
  rw [hweight, card_localH2_eq_card_kummerHom K p A hA hpA] at hEuler
  let e₀ : continuousCohomology 0 A ≃ A.ρ.invariants := Equiv.ofBijective (zeroIso A).hom
    (ConcreteCategory.bijective_of_isIso (zeroIso A).hom)
  let : Finite (continuousCohomology 0 A) := Finite.of_injective e₀ e₀.injective
  have hf : Nat.card (continuousCohomology 0 A) ≠ 0 := Nat.card_pos.ne'
  have hc := card_crossedHom_mul_card_continuousH0 A hA
  rw [hEuler] at hc
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hf)
  rw [hc, pow_succ]
  ac_rfl

end LocalField

section Padic

open LocalFieldTheory.DiscreteValuationField.Examples.Qp

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Gp" => Gal(SeparableClosure ℚ_[p] / ℚ_[p])

private theorem padic_localIntegerValuation_eq :
    localIntegerValuation Kp = padicDVRValuation p := by
  let w := padicDVRValuation p
  let : w.Compatible := (padicDVRValuation_isEquiv_valuativeRelValuation p).symm.compatible
  ext x
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
  have h := normalizedValue_eq_withZeroLog_of_surjective Kp w
    (LocalFieldTheory.Padic.padicDVRValuation_surjective p) (Units.mk0 x hx)
  rw [LocalFieldTheory.IsNonarchimedeanLocalField.v_apply, WithZero.toAdd_unzero_eq_log] at h
  change WithZero.log (localIntegerValuation Kp x) = WithZero.log (w x) at h
  have hv0 := (Valuation.ne_zero_iff (localIntegerValuation Kp)).2 hx
  have hw0 := (Valuation.ne_zero_iff w).2 hx
  simpa only [WithZero.exp_log hv0, WithZero.exp_log hw0] using congrArg WithZero.exp h

private theorem padic_normalizedLocalParameters :
    let v := localIntegerValuation Kp
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    F.residueCharacteristic = p ∧ Module.finrank ℚ_[F.residueCharacteristic] Kp = 1 := by
  let P (v : _root_.Valuation Kp (WithZero (Multiplicative ℤ))) : Prop :=
    ∀ [ValuationTheory.DiscreteValuationField.Valuation.IsCompleteDiscrete v]
      [Finite (IsLocalRing.ResidueField v.valuationSubring)],
      let F := LocalField.ofWithZeroValuation v
      let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
      F.residueCharacteristic = p ∧ Module.finrank ℚ_[F.residueCharacteristic] Kp = 1
  have hP : P (padicDVRValuation p) := by
    intro _ _
    exact ⟨LocalFieldTheory.Padic.padic_residueCharacteristic_eq p,
      LocalFieldTheory.Padic.padic_finrank_eq_one p⟩
  have hv := @Eq.mpr (P (localIntegerValuation Kp)) (P (padicDVRValuation p))
    (congrArg P (padic_localIntegerValuation_eq p)) @hP
  exact hv

/-- The exact crossed-homomorphism count over the actual p-adic field. -/
theorem card_padicCrossedHom_prime (A : TopRep ℤ Gp) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : Gp × A => A.ρ ga.1 ga.2)) (hpA : ∀ a : A, p • a = 0) :
    Nat.card (CrossedHom A) = Nat.card A ^ 2 * Nat.card (A ⟶ separableMuTopRep Kp p) := by
  let v := localIntegerValuation Kp
  let F := LocalField.ofWithZeroValuation v
  let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
  let q := F.residueCharacteristic
  let d := Module.finrank ℚ_[q] Kp
  have hparams : q = p ∧ d = 1 := padic_normalizedLocalParameters p
  have hqA : ∀ a : A, q • a = 0 := by rw [hparams.1]; exact hpA
  have h := card_localCrossedHom_prime Kp A hA hqA
  change Nat.card (CrossedHom A) = Nat.card A ^ (d + 1) *
    Nat.card (A ⟶ separableMuTopRep Kp q) at h
  rw [hparams.2, hparams.1] at h
  exact h

/-- After the tame crossed-homomorphism count, the actual arithmetic count leaves
one factor of the coefficient order and the equivariant Kummer maps. -/
theorem card_padicSplitWildHom_prime
    {T : Type} [Group T] [TopologicalSpace T]
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (hs : π.comp s = ContinuousMonoidHom.id T)
    (A : TopRep ℤ T) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ta : T × A => A.ρ ta.1 ta.2)) (hpA : ∀ a : A, p • a = 0)
    (htame : Nat.card (CrossedHom A) = Nat.card A) :
    let B := TopRep.res π.toMonoidHom A
    Nat.card {χ : π.toMonoidHom.ker →ₜ* Multiplicative A //
      ∀ t : T, ∀ x : π.toMonoidHom.ker,
        (χ (MulAut.conjNormal (s t) x)).toAdd = A.ρ t (χ x).toAdd} =
      Nat.card A * Nat.card (B ⟶ separableMuTopRep Kp p) := by
  intro B
  let : Finite B := inferInstanceAs (Finite A)
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology A)
  have hB : Continuous (fun ga : Gp × B => B.ρ ga.1 ga.2) :=
    hA.comp (π.continuous_toFun.prodMap (continuous_id : Continuous (id : A → A)))
  have h := card_padicCrossedHom_prime p B hB (fun b => hpA b)
  have he := Nat.card_congr (splitCrossedHomEquiv π s hs A)
  change Nat.card (CrossedHom B) = _ at he
  rw [Nat.card_prod, htame, h] at he
  have hcard : Nat.card B = Nat.card A := rfl
  rw [hcard] at he
  have hpos : 0 < Nat.card A := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← he, pow_two]
  ac_rfl

/-- On a quotient carrying the mod-`p` cyclotomic character, the Kummer dual term
counts exactly the additive maps with the cyclotomic scalar equivariance. -/
theorem card_padicKummerHom_eq_cyclotomic
    {T : Type} [Group T] [TopologicalSpace T] (π : Gp →ₜ* T)
    (hπ : Function.Surjective π) (A : TopRep ℤ T) [DiscreteTopology A]
    {ζ : SeparableClosure Kp} (hζ : IsPrimitiveRoot ζ p) (χ : T →ₜ* (ZMod p)ˣ)
    (hχ : ∀ g : Gp, χ (π g) = CyclotomicMarking.padicModCyclotomicCharacter hζ g) :
    let B := TopRep.res π.toMonoidHom A
    Nat.card (B ⟶ separableMuTopRep Kp p) =
      Nat.card {f : A →+ ZMod p // ∀ t : T, ∀ a : A, f (A.ρ t a) = (χ t : ZMod p) * f a} := by
  intro B
  let M := separableMuTopRep Kp p
  let : Module ℤ A := A.hV2
  let : Module ℤ B := B.hV2
  let : Module ℤ M := M.hV2
  let : DiscreteTopology B := inferInstanceAs (DiscreteTopology A)
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e := separableMuCoordinates Kp p hζ
  have he (g : Gp) (x : ZMod p) : M.ρ g (e x) = e ((χ (π g) : ZMod p) * x) := by
    have hf := CyclotomicMarking.padicModCyclotomicCharacter_spec hζ g
    rw [← hχ g] at hf
    exact (separableMuCoordinates_equivariant Kp p hζ g (χ (π g) : ZMod p) hf x).symm
  let X := {f : A →+ ZMod p // ∀ t : T, ∀ a : A, f (A.ρ t a) = (χ t : ZMod p) * f a}
  let toCoord (f : B ⟶ M) : X := by
    let f₀ : A →+ M := f.hom.toContinuousLinearMap.toLinearMap.toAddMonoidHom
    refine ⟨e.symm.toAddMonoidHom.comp f₀, ?_⟩
    intro t a
    obtain ⟨g, rfl⟩ := hπ t
    apply e.injective
    change e (e.symm (f (B.ρ g a))) = e ((χ (π g) : ZMod p) * e.symm (f a))
    rw [e.apply_symm_apply, ← he, e.apply_symm_apply]
    exact f.hom.isIntertwining g a
  let fromCoord (f : X) : B ⟶ M := by
    let f₀ : B →+ M := e.toAddMonoidHom.comp f.val
    let l : B →ₗ[ℤ] M :=
      { toFun := f₀
        map_add' := f₀.map_add
        map_smul' := fun m a =>
          (congrArg f₀ (int_smul_eq_zsmul B.hV2 m a)).trans
            ((map_zsmul f₀ m a).trans (int_smul_eq_zsmul M.hV2 m (f₀ a)).symm) }
    exact ConcreteCategory.ofHom (C := TopRep ℤ Gp)
      { toLinearMap := l
        cont := continuous_of_discreteTopology
        isIntertwining' := fun g => by
          apply ContinuousLinearMap.ext
          intro a
          change e (f.val (A.ρ (π g) a)) = M.ρ g (e (f.val a))
          rw [f.property, he] }
  refine Nat.card_congr ⟨toCoord, fromCoord, ?_, ?_⟩
  · intro f
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext (π₁ := B.ρ) (π₂ := M.ρ)
    apply ContinuousLinearMap.ext
    intro a
    exact e.apply_symm_apply (f a)
  · intro f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    exact e.symm_apply_apply (f.val a)

end Padic

end JannsenWingberg.Arithmetic
