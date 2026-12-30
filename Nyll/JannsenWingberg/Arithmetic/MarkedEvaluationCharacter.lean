/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluationConjugation
public import Nyll.JannsenWingberg.Arithmetic.IntegralTameKummerEvaluation
public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.MarkedPlane
public import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.UnramifiedComparison
import Nyll.GaloisCohomology.Kummer.Concrete.FixedSubgroupConjugation
import Nyll.JannsenWingberg.Arithmetic.PrimePowerSquareCharacter
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The square-coefficient evaluation character on the actual marked Galois subgroup -/

public section

noncomputable section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ContinuousCohomology KummerTheory LocalClassFieldTheory LocalFieldTheory
open SchemeTheory ProCGroups ProCGroups.ProC
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

open ArithmeticTame CyclotomicMarking

attribute [local instance] stageSeparableClosureAlgebra

universe u

/-- The original tame section restricts to its open marked preimage. -/
@[expose] def markedTameSectionRestriction (q : ℕ) {G : Type u}
    [Group G] [TopologicalSpace G] (π : G →ₜ* TamePresentation.Carrier q)
    (s : TamePresentation.Carrier q →ₜ* G)
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    (J : OpenNormalSubgroup (TamePresentation.Carrier q)) :
    (J : Subgroup (TamePresentation.Carrier q)) →ₜ* (markedPreimage π J : Subgroup G) :=
  ⟨(s.toMonoidHom.comp (J : Subgroup (TamePresentation.Carrier q)).subtype).codRestrict _
    (fun x => by
      change π (s (x : TamePresentation.Carrier q)) ∈ J.toSubgroup
      rw [show π (s (x : TamePresentation.Carrier q)) = (x : TamePresentation.Carrier q) from
        DFunLike.congr_fun hs x.val]
      exact x.property), (s.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩

private theorem kummerCoefficient_action_eq_of_root_fixed {K : Type*} [Field K]
    (n : ℕ) [NeZero n] (hn : n ≠ 1) {ζ : SeparableClosure K}
    (hζ : IsPrimitiveRoot ζ n) (g : Gal(SeparableClosure K/K)) (hg : g ζ = ζ)
    (x : separableMuTopRep K n) : (separableMuTopRep K n).ρ g x = x := by
  obtain ⟨y, rfl⟩ := (separableMuCoordinates K n hζ).surjective x
  have hRoot : g ζ = ζ ^ ((1 : ZMod n).val) := by rw [ZMod.val_one'' hn, pow_one, hg]
  have hv := separableMuCoordinates_equivariant K n hζ g 1 hRoot y
  rw [one_smul] at hv
  exact hv.symm

private theorem conjugation_section_inverse {B C : Type*} [Group B] [Group C]
    (s : B →* C) (t a : B) : s t * s (t⁻¹ * a * (t⁻¹)⁻¹) * (s t)⁻¹ = s a := by
  calc
    _ = s (t * (t⁻¹ * a * (t⁻¹)⁻¹) * t⁻¹) := by simp only [map_mul, map_inv]
    _ = _ := congrArg s (by group)

private theorem kummerEvaluationFunctional_congr_arg {K : Type*} [Field K]
    (n : ℕ) [NeZero n] {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ n)
    {a a' : Gal(SeparableClosure K/K)} (h : a = a')
    (ha : ∀ m : separableMuTopRep K n, (separableMuTopRep K n).ρ a m = m)
    (ha' : ∀ m : separableMuTopRep K n, (separableMuTopRep K n).ρ a' m = m) :
    kummerEvaluationFunctional K n hζ a ha = kummerEvaluationFunctional K n hζ a' ha' := by
  subst a'
  rfl

section Field

variable {K : Type u} [Field K]

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)

@[reducible] local instance markedEvaluationStageSMul (E : IntermediateField K Ω) :
    SMul E (SeparableClosure E) := (stageSeparableClosureAlgebra K E).toSMul

local instance markedEvaluationAbsoluteIsTopologicalGroup :
    IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance markedEvaluationOpenIsTopologicalGroup
    (U : OpenSubgroup Gal(SeparableClosure K/K)) : IsTopologicalGroup U :=
  inferInstanceAs (IsTopologicalGroup U.toSubgroup)

private theorem fixedFieldAbsoluteEquiv_conjNormal
    (U : OpenSubgroup Γ) [U.toSubgroup.Normal] (E : IntermediateField K Ω)
    (A : Gal(SeparableClosure E/E) ≃ₜ* U) (d : Ω ≃ₐ[E] SeparableClosure E)
    (hd : ∀ (g : Gal(SeparableClosure E/E)) (x : Ω), d ((A g : Γ) x) = g (d x))
    (σ : Γ) (τ : E ≃+* E) (j : SeparableClosure E ≃+* SeparableClosure E)
    (hj : ∀ x : E, j (algebraMap E (SeparableClosure E) x) =
      algebraMap E (SeparableClosure E) (τ x))
    (hlift : ∀ x : Ω, j (d x) = d (σ x)) (x : Gal(SeparableClosure E/E)) :
    A (semilinearGaloisConjugateContinuousEquiv τ j hj x) = MulAut.conjNormal σ (A x) := by
  let c := semilinearGaloisConjugateContinuousEquiv τ j hj
  apply Subtype.ext
  apply AlgEquiv.ext
  intro y
  apply d.injective
  have hInv : j.symm (d y) = d (σ⁻¹ y) := j.injective (by
    rw [j.apply_symm_apply, hlift]
    exact congrArg d (σ.apply_symm_apply y).symm)
  have hConj : (c x) (d y) = j (x (j.symm (d y))) :=
    semilinearGaloisConjugate_apply τ j hj x (d y)
  calc
    d ((A (c x) : Γ) y) = (c x) (d y) := hd (c x) y
    _ = j (x (d (σ⁻¹ y))) := hConj.trans (congrArg (fun z => j (x z)) hInv)
    _ = j (d ((A x : Γ) (σ⁻¹ y))) := congrArg j (hd x (σ⁻¹ y)).symm
    _ = _ := hlift _

section LocalField

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

private theorem valuationCompatible_intermediateAutomorphism
    (E : IntermediateField K Ω) [FiniteDimensional K E] [ValuativeRel E]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E)]
    (σ : Gal(E/K)) : SemilinearValuationCompatible E E σ.toRingEquiv := by
  let : Algebra E E := σ.toRingEquiv.toRingHom.toAlgebra
  change (ValuativeRel.valuation E).HasExtension (ValuativeRel.valuation E)
  constructor
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  change ValuativeRel.valuation E x ≤ 1 ↔ ValuativeRel.valuation E (σ x) ≤ 1
  rw [← (ValuativeRel.valuation E).mem_valuationSubring_iff,
    ← (ValuativeRel.valuation E).mem_valuationSubring_iff]
  conv_lhs => rw [← localSeparableValuationSubring_comap_embedding K E (E.val.comp σ.toAlgHom)]
  conv_rhs => rw [← localSeparableValuationSubring_comap_embedding K E E.val]
  exact Iff.rfl

private theorem markedEvaluationCharacter_equivariant (n q r : ℕ) [NeZero n]
    (hDiv : n ∣ q ^ r)
    (U : OpenSubgroup Gal(SeparableClosure K/K)) [U.toSubgroup.Normal]
    (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsGalois K E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E)]
    (A : Gal(SeparableClosure E/E) ≃ₜ* U) (d : Ω ≃ₐ[E] SeparableClosure E)
    (hd : ∀ (g : Gal(SeparableClosure E/E)) (x : Ω), d ((A g : Γ) x) = g (d x))
    (s : TamePresentation.Carrier q →ₜ* Γ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier q))
    (sE : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* Gal(SeparableClosure E/E))
    (hsE : ∀ x : (J : Subgroup (TamePresentation.Carrier q)), (A (sE x) : Γ) = s x.val)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) (eζ : IsPrimitiveRoot (d ζ) n)
    (a : (J : Subgroup (TamePresentation.Carrier q)))
    (hAct : ∀ x : (J : Subgroup (TamePresentation.Carrier q)), ∀ m : separableMuTopRep E n,
      (separableMuTopRep E n).ρ (sE x) m = m)
    (hPos : 0 < n) (hnE : (n : E) ≠ 0)
    (zE : ContinuousH1ZMod (p := n) (G := Gal(SeparableClosure E/E)))
    (hzE : ∀ y, primeCharacterKummerPairing E ⟨n, hPos⟩ hnE (integralCharacterClass zE) y =
      kummerEvaluationFunctional E n eζ (sE a) (hAct a) y) :
    ∀ (t : TamePresentation.Carrier q) (g : U),
      zE (Additive.ofMul (A.symm (MulAut.conjNormal (s t) g))) =
        (hζ.autToPow K (s t) : ZMod n) * zE (Additive.ofMul (A.symm g)) := by
  intro t g
  let ΩE := SeparableClosure E
  let GE := Gal(ΩE/E)
  let aE := sE a
  let ℓ := kummerEvaluationFunctional E n eζ aE (hAct a)
  let σ := s t
  let τ := (σ.restrictNormal E).toRingEquiv
  let j : ΩE ≃+* ΩE := d.toRingEquiv.symm.trans (σ.toRingEquiv.trans d.toRingEquiv)
  have hLift (x : Ω) : j (d x) = d (σ x) := by
    change d (σ (d.symm (d x))) = d (σ x)
    exact congrArg (fun z => d (σ z)) (d.symm_apply_apply x)
  have hj (x : E) : j (algebraMap E ΩE x) = algebraMap E ΩE (τ x) :=
    (congrArg j (d.commutes x).symm).trans ((hLift _).trans
      ((congrArg d (galois_restrictNormal_algebraMap E σ x)).trans (d.commutes (τ x))))
  let c := semilinearGaloisConjugateContinuousEquiv τ j hj
  have hc (x : GE) : A (c x) = MulAut.conjNormal σ (A x) :=
    fixedFieldAbsoluteEquiv_conjNormal U E A d hd σ τ j hj hLift x
  let b := MulAut.conjNormal t⁻¹ a
  have hb : c (sE b) = aE := by
    apply A.injective
    rw [hc]
    apply Subtype.ext
    change σ * (A (sE b) : Γ) * σ⁻¹ = (A (sE a) : Γ)
    rw [hsE, hsE]
    change s t * s (t⁻¹ * a.val * (t⁻¹)⁻¹) * (s t)⁻¹ = s a.val
    exact conjugation_section_inverse s.toMonoidHom t a.val
  let rG := separableKummerConjugationPullback E τ j hj
  have hr : rG aE = sE b := c.injective ((c.apply_symm_apply aE).trans hb.symm)
  have hAct' (m : separableMuTopRep E n) :
      (separableMuTopRep E n).ρ (rG aE) m = m :=
    (congrArg (fun x : GE => (separableMuTopRep E n).ρ x m) hr).trans (hAct b m)
  have hEval (y : continuousCohomology 1 (separableMuTopRep E n)) :
      kummerEvaluationFunctional E n eζ (rG aE) hAct' y = ℓ y := by
    have hh := integralKummerEvaluationFunctional_tameSection_conj E n q r hDiv
      eζ J sE hAct t⁻¹ a y
    have heq := kummerEvaluationFunctional_congr_arg n eζ hr hAct' (hAct b)
    exact (congrArg (fun f => f y) heq).trans hh
  let β := (hζ.autToPow K σ : ZMod n)
  have hβ : j (d ζ) = (d ζ) ^ β.val :=
    (hLift ζ).trans
      ((congrArg d (hζ.autToPow_spec K σ).symm).trans (map_pow d _ _))
  let nPos : ℕ+ := ⟨n, hPos⟩
  have hEig := character_represents_kummerEvaluation_conjugation E τ j hj
    (valuationCompatible_intermediateAutomorphism E (σ.restrictNormal E))
    nPos hnE eζ β hβ aE (hAct a) hAct' zE hzE hEval (A.symm g)
  have hInner : c (A.symm g) = A.symm (MulAut.conjNormal σ g) := A.injective
    ((hc _).trans ((congrArg (MulAut.conjNormal σ) (A.apply_symm_apply g)).trans
      (A.apply_symm_apply (MulAut.conjNormal σ g)).symm))
  exact (congrArg (fun x => zE (Additive.ofMul x)) hInner).symm.trans hEig

section CharacteristicZero

variable [CharZero K]

/-- The two Kummer pairing identities of the same square-coefficient evaluation
character over the literal finite fixed field, with the given compatible roots.
The modulus and original local field are unrestricted. -/
@[expose] def IsMarkedPrimeSquareEvaluationCharacter (n : ℕ) [NeZero n]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (a : U)
    (ζ : SeparableClosure K) (z : ContinuousH1ZMod (p := n ^ 2) (G := U)) : Prop :=
  let E : IntermediateField K Ω := IntermediateField.fixedField U.toSubgroup
  ∃ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
    let _ : FiniteDimensional K E := hFinite
    let _ : TopologicalSpace E :=
      (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
    let _ : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
    let _ : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
    let _ : CommSemiring E := (inferInstance : Field E).toSemifield.toCommSemiring
    let _ : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
    let A : Gal(SeparableClosure E/E) ≃ₜ* U := fixedFieldAbsoluteEquiv K U E hFix
    let aE := A.symm a
    let zE : ContinuousH1ZMod (p := n ^ 2) (G := Gal(SeparableClosure E/E)) :=
      z.comp ⟨A.toMulEquiv.toMonoidHom.toAdditive, A.continuous_toFun⟩
    let n₁ : ℕ+ := ⟨n, NeZero.pos n⟩
    let n₂ : ℕ+ := ⟨n ^ 2, pow_pos (NeZero.pos n) 2⟩
    let hDiv : n ∣ n ^ 2 := dvd_pow_self n (by decide : (2 : ℕ) ≠ 0)
    ∃ (d : Ω ≃ₐ[E] SeparableClosure E),
      (∀ (g : Gal(SeparableClosure E/E)) (x : Ω), d ((A g : Γ) x) = g (d x)) ∧
      ∃ (hζ₂ : IsPrimitiveRoot (d ζ) (n ^ 2)) (hζ₁ : IsPrimitiveRoot ((d ζ) ^ n) n)
        (ha₂ : ∀ x : separableMuTopRep E (n ^ 2), (separableMuTopRep E (n ^ 2)).ρ aE x = x)
        (ha₁ : ∀ x : separableMuTopRep E n, (separableMuTopRep E n).ρ aE x = x),
        (∀ y, primeCharacterKummerPairing E n₂
          (Nat.cast_ne_zero.mpr (pow_ne_zero 2 (NeZero.ne n))) (integralCharacterClass zE) y =
          kummerEvaluationFunctional E (n ^ 2) hζ₂ aE ha₂ y) ∧
        ∀ y, primeCharacterKummerPairing E n₁ (Nat.cast_ne_zero.mpr (NeZero.ne n))
          (integralCharacterClass (reduceZModCharacter hDiv zE)) y =
          kummerEvaluationFunctional E n hζ₁ aE ha₁ y

/-- On the original marked subgroup, the given square root determines an actual
square-coefficient Kummer evaluation character. Its reduction uses the same root
and evaluating element, and the same character transforms by the original section's
actual square-coefficient cyclotomic action. -/
theorem exists_markedIntegralSquareEvaluationCharacter (n q r : ℕ) [NeZero n]
    (hn : 1 < n) (hDiv : n ^ 2 ∣ q ^ r)
    (π : Gal(SeparableClosure K/K) →ₜ* TamePresentation.Carrier q)
    (s : TamePresentation.Carrier q →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q))
    (J : OpenNormalSubgroup (TamePresentation.Carrier q))
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (n ^ 2))
    (hFixed : ∀ g : (markedPreimage π J : Subgroup Γ), (g : Γ) (ζ ^ n) = ζ ^ n)
    (hS : ∀ t : (J : Subgroup (TamePresentation.Carrier q)), hζ.autToPow K (s t.val) = 1)
    (a : (J : Subgroup (TamePresentation.Carrier q))) :
    ∃ z : ContinuousH1ZMod (p := n ^ 2) (G := (markedPreimage π J : Subgroup Γ)),
      IsMarkedPrimeSquareEvaluationCharacter n (markedPreimage π J).toOpenSubgroup
        (markedTameSectionRestriction q π s hs J a) ζ z ∧
      ∀ (t : TamePresentation.Carrier q) (g : (markedPreimage π J : Subgroup Γ)),
        z (Additive.ofMul (MulAut.conjNormal (s t) g)) =
          (hζ.autToPow K (s t) : ZMod (n ^ 2)) * z (Additive.ofMul g) := by
  let U := (markedPreimage π J).toOpenSubgroup
  let E : IntermediateField K Ω := IntermediateField.fixedField U.toSubgroup
  let s₀ := markedTameSectionRestriction q π s hs J
  have hζ₀ : IsPrimitiveRoot (ζ ^ n) n :=
    IsPrimitiveRoot.pow (pow_pos (NeZero.pos n) 2) hζ (pow_two n)
  obtain ⟨hFinite, hFix, ζ₁, hζ₁, hζ₁val⟩ :=
    openFixedField_finite_contains_primitiveRoot K U hζ₀ hFixed
  let : FiniteDimensional K E := hFinite
  let : U.toSubgroup.Normal := (markedPreimage π J).isNormal'
  let : IsGalois K E := IsGalois.of_fixedField_normal_subgroup U.toSubgroup
  let : TopologicalSpace E :=
    (finiteExtensionSpectralNormedField K E).toUniformSpace.toTopologicalSpace
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let : Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension K E
  let : CommSemiring E := (inferInstance : Field E).toSemifield.toCommSemiring
  let : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  obtain ⟨d, hd⟩ := exists_fixedFieldAbsoluteEquiv_commutes K U E hFix
  let A : Gal(SeparableClosure E/E) ≃ₜ* U := fixedFieldAbsoluteEquiv K U E hFix
  let GE := Gal(SeparableClosure E/E)
  let eζ := hζ.map_of_injective (f := d) d.injective
  let sE : (J : Subgroup (TamePresentation.Carrier q)) →ₜ* GE :=
    (ContinuousMonoidHom.ofClass A.symm).comp s₀
  let aE := sE a
  have hsE (x : (J : Subgroup (TamePresentation.Carrier q))) : A (sE x) = s₀ x :=
    A.apply_symm_apply _
  have hn₂ : n ^ 2 ≠ 1 := (one_lt_pow₀ hn (by decide : (2 : ℕ) ≠ 0)).ne'
  have hAct (x : (J : Subgroup (TamePresentation.Carrier q)))
      (m : separableMuTopRep E (n ^ 2)) :
      (separableMuTopRep E (n ^ 2)).ρ (sE x) m = m := by
    apply kummerCoefficient_action_eq_of_root_fixed _ hn₂ eζ
    rw [← hd, hsE]
    change d (s x.val ζ) = d ζ
    apply congrArg d
    rw [← hζ.autToPow_spec K, hS x, Units.val_one, ZMod.val_one'' hn₂, pow_one]
  have hRoot : (d ζ) ^ n = algebraMap E (SeparableClosure E) ζ₁ := by
    rw [← map_pow, ← hζ₁val]
    exact d.commutes ζ₁
  have eζ₁ : IsPrimitiveRoot ((d ζ) ^ n) n := by
    rw [hRoot]
    exact hζ₁.map_of_injective (f := algebraMap E (SeparableClosure E))
      (algebraMap E (SeparableClosure E)).injective
  have hAct₁ (m : separableMuTopRep E n) : (separableMuTopRep E n).ρ aE m = m := by
    apply kummerCoefficient_action_eq_of_root_fixed n hn.ne' eζ₁
    rw [hRoot]
    exact aE.commutes ζ₁
  let n₁ : ℕ+ := ⟨n, NeZero.pos n⟩
  obtain ⟨zE, hzE, hred, _⟩ :=
    exists_integralKummerEvaluationCharacter_lift E n₁ eζ eζ₁ aE hAct₁ (hAct a)
  let z : ContinuousH1ZMod (p := n ^ 2) (G := U) :=
    zE.comp ⟨A.symm.toMulEquiv.toMonoidHom.toAdditive, A.symm.continuous_toFun⟩
  have hzA : z.comp ⟨A.toMulEquiv.toMonoidHom.toAdditive, A.continuous_toFun⟩ = zE := by
    apply ContinuousAddMonoidHom.ext
    intro x
    change zE (Additive.ofMul (A.symm (A x.toMul))) = zE x
    exact congrArg (fun g => zE (Additive.ofMul g)) (A.symm_apply_apply x.toMul)
  refine ⟨z, ?_, ?_⟩
  · change IsMarkedPrimeSquareEvaluationCharacter n U (s₀ a) ζ z
    refine ⟨hFinite, hFix, d, hd, eζ, eζ₁, hAct a, hAct₁, ?_, ?_⟩
    · intro y
      exact (congrArg (fun c => primeCharacterKummerPairing E _ _ (integralCharacterClass c) y)
        hzA).trans (hzE y)
    · intro y
      have hDiv₁ : n ∣ n ^ 2 := dvd_pow_self n (by decide : (2 : ℕ) ≠ 0)
      exact (congrArg (fun c => primeCharacterKummerPairing E _ _
        (integralCharacterClass (reduceZModCharacter hDiv₁ c)) y) hzA).trans (hred y)
  exact markedEvaluationCharacter_equivariant (n ^ 2) q r hDiv U E A d hd s J sE
    (fun x => congrArg Subtype.val (hsE x)) hζ eζ a hAct
    (pow_pos (NeZero.pos n) 2) (Nat.cast_ne_zero.mpr (pow_ne_zero 2 (NeZero.ne n))) zE hzE

/-- A cofinal factorial stage in the same marked tame quotient supplies the
actual Frobenius power, its integral degree and its square-coefficient Kummer
evaluation character. The original section is retained. Both root actions
and the prescribed finite quotient are killed on the chosen tame stage, whose
image in that quotient is exactly the image of the original wild kernel. -/
theorem exists_cofinalMarkedIntegralEvaluationData (p : ℕ) [Fact p.Prime]
    (m : ℕ) (hm : 0 < m) (q : ℕ) (hq : 1 < q) (hpq : p ∣ q)
    {T₀ : Type u} [Group T₀] [TopologicalSpace T₀]
    (eT : TamePresentation.Carrier q ≃ₜ* T₀)
    (π : Gal(SeparableClosure K/K) →ₜ* T₀) (s : T₀ →ₜ* Gal(SeparableClosure K/K))
    (hs : π.comp s = ContinuousMonoidHom.id T₀)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ ((p ^ m) ^ 2))
    (hRoot : IsPrimitiveRoot (ζ ^ (p ^ m)) (p ^ m))
    (χ : T₀ →ₜ* (ZMod (p ^ m))ˣ)
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hRoot.autToPow K g)
    {M : ℕ} (hM : 0 < M) (V : OpenNormalSubgroup Gal(SeparableClosure K/K)) :
    let π' := (ContinuousMonoidHom.ofClass eT.symm).comp π
    let s' := s.comp (ContinuousMonoidHom.ofClass eT)
    let χ' := χ.comp (ContinuousMonoidHom.ofClass eT)
    π'.comp s' = ContinuousMonoidHom.id (TamePresentation.Carrier q) ∧
    ∃ (k : ℕ) (J : OpenNormalSubgroup (TamePresentation.Carrier q)),
      (J : Subgroup (TamePresentation.Carrier q)) = TamePresentation.stageKernel q M k ∧
      J.toSubgroup ≤ χ'.toMonoidHom.ker ∧
      (∀ t : J.toSubgroup, hζ.autToPow K (s' t.val) = 1) ∧
      J.toSubgroup ≤ (V : Subgroup Gal(SeparableClosure K/K)).comap s'.toMonoidHom ∧
      (markedPreimage ((ContinuousMonoidHom.ofClass eT.symm).comp π) J :
        Subgroup Gal(SeparableClosure K/K)).map
        (OpenNormalSubgroup.quotientProj V).toMonoidHom =
        π.toMonoidHom.ker.map (OpenNormalSubgroup.quotientProj V).toMonoidHom ∧
      let D := (markedPreimage
        ((ContinuousMonoidHom.ofClass eT.symm).comp π) J :
        Subgroup Gal(SeparableClosure K/K))
      ∃ (a : D) (d : D →ₜ* ClassFormation.ZHatMul)
        (z : ContinuousH1ZMod (p := (p ^ m) ^ 2) (G := D)),
        (a : Gal(SeparableClosure K/K)) =
          s' (TamePresentation.sigma q ^ TamePresentation.frobeniusPeriod M k) ∧
        d a = Multiplicative.ofAdd (1 : ClassFormation.ZHat) ∧
        (∀ x : D, (x : Gal(SeparableClosure K/K)) ∈ π.toMonoidHom.ker → d x = 1) ∧
        (∀ (g : Gal(SeparableClosure K/K)) (x : D), d (MulAut.conjNormal g x) = d x) ∧
        (∀ (t : TamePresentation.Carrier q) (c : D →ₜ* Multiplicative (ZMod (p ^ m))),
          c (MulAut.conjNormal (s' t) a) = c a) ∧
        hζ.autToPow K a.val = 1 ∧
        IsMarkedPrimeSquareEvaluationCharacter (p ^ m)
          (markedPreimage
            ((ContinuousMonoidHom.ofClass eT.symm).comp π) J).toOpenSubgroup
          a ζ z ∧
        ∀ (t : TamePresentation.Carrier q) (x : D),
          z (Additive.ofMul (MulAut.conjNormal (s' t) x)) =
            (hζ.autToPow K (s' t) : ZMod ((p ^ m) ^ 2)) * z (Additive.ofMul x) := by
  intro π' s' χ'
  have hp : p.Prime := Fact.out
  have hs' : π'.comp s' = ContinuousMonoidHom.id (TamePresentation.Carrier q) := by
    apply ContinuousMonoidHom.ext
    intro t
    change eT.symm (π (s (eT t))) = t
    rw [show π (s (eT t)) = eT t from DFunLike.congr_fun hs (eT t), eT.symm_apply_apply]
  have hχ' (x : Gal(SeparableClosure K/K)) : χ' (π' x) = hRoot.autToPow K x := by
    change χ (eT (eT.symm (π x))) = hRoot.autToPow K x
    rw [eT.apply_symm_apply]
    exact hχ x
  let : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let : ∀ i : ℕ, HasEnoughRootsOfUnity (SeparableClosure K) (p ^ i) := fun _ => inferInstance
  let ψ := (primePowerSquareRootCharacter K (SeparableClosure K) p m hζ).comp s'
  let F := OpenNormalSubgroup.comap s'.toMonoidHom s'.continuous_toFun V
  let C := OpenNormalSubgroup.ker χ'
  let B := OpenNormalSubgroup.ker ψ
  have hStage := TamePresentation.exists_stageKernel_le_openNormalSubgroup (q := q)
    (lt_trans Nat.zero_lt_one hq) M ((F ⊓ C) ⊓ B)
  obtain ⟨k, hk⟩ := hStage
  let J : OpenNormalSubgroup (TamePresentation.Carrier q) :=
    ⟨⟨TamePresentation.stageKernel q M k, TamePresentation.stageKernel_isOpen hq hM k⟩,
      TamePresentation.stageKernel_normal q M k⟩
  have hF : J.toSubgroup ≤
      (V : Subgroup Gal(SeparableClosure K/K)).comap s'.toMonoidHom :=
    fun _ ht => (hk ht).1.1
  have hJχ : J.toSubgroup ≤ χ'.toMonoidHom.ker := fun _ ht => (hk ht).1.2
  have hS (t : J.toSubgroup) : hζ.autToPow K (s' t.val) = 1 :=
    MonoidHom.mem_ker.mp (hk t.property).2
  have hKer : π'.toMonoidHom.ker = π.toMonoidHom.ker :=
    MonoidHom.ker_comp_of_injective π.toMonoidHom
      eT.symm.toMulEquiv.toMonoidHom eT.symm.injective
  let qV := OpenNormalSubgroup.quotientProj V
  have hImage : (markedPreimage π' J : Subgroup Gal(SeparableClosure K/K)).map
      qV.toMonoidHom = π.toMonoidHom.ker.map qV.toMonoidHom := by
    rw [← hKer]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hπx : π' x ∈ J.toSubgroup := hx
      have hxV : s' (π' x) ∈ (V : Subgroup Gal(SeparableClosure K/K)) := hF hπx
      have hπs : π' (s' (π' x)) = π' x := DFunLike.congr_fun hs' (π' x)
      refine ⟨x * (s' (π' x))⁻¹, MonoidHom.mem_ker.mpr ?_, ?_⟩
      · change π' (x * (s' (π' x))⁻¹) = 1
        rw [map_mul, map_inv, hπs, mul_inv_cancel]
      · change qV (x * (s' (π' x))⁻¹) = qV x
        rw [map_mul, map_inv,
          show qV (s' (π' x)) = 1 from OpenNormalSubgroup.quotientProj_eq_one_iff.mpr hxV,
          inv_one, mul_one]
    · apply Subgroup.map_mono
      intro x hx
      change π' x ∈ J.toSubgroup
      rw [show π' x = 1 from MonoidHom.mem_ker.mp hx]
      exact J.one_mem
  refine ⟨hs', k, J, rfl, hJχ, hS, hF, hImage, ?_⟩
  intro D
  let nPos : ℕ+ := ⟨p ^ m, pow_pos hp.pos m⟩
  have hDivSquare : (p ^ m) ^ 2 ∣ q ^ (m * 2) := by
    rw [← pow_mul]
    exact pow_dvd_pow_of_dvd hpq (m * 2)
  have hDiv : p ^ m ∣ q ^ (m * 2) :=
    (dvd_pow_self (p ^ m) (by decide : (2 : ℕ) ≠ 0)).trans hDivSquare
  have hCoordinates :=
    exists_markedUnramifiedCoordinates q nPos (m * 2) hDiv π' s' hs' hM k J rfl
  obtain ⟨a, d, ha, hda, hdKer, hdInv, hEval⟩ := hCoordinates
  let aJ : J.toSubgroup := ⟨π' a.val, a.property⟩
  have haJ : aJ.val = TamePresentation.sigma q ^ TamePresentation.frobeniusPeriod M k := by
    change π' a.val = TamePresentation.sigma q ^ TamePresentation.frobeniusPeriod M k
    rw [ha]
    exact DFunLike.congr_fun hs' _
  have haLift : markedTameSectionRestriction q π' s' hs' J aJ = a := by
    apply Subtype.ext
    change s' aJ.val = a.val
    rw [haJ, ha]
  have haRoot : hζ.autToPow K a.val = 1 :=
    (congrArg (hζ.autToPow K) (congrArg Subtype.val haLift)).symm.trans (hS aJ)
  have hFixed (x : D) : (x : Gal(SeparableClosure K/K)) (ζ ^ (p ^ m)) = ζ ^ (p ^ m) := by
    have hval : hRoot.autToPow K x.val = 1 :=
      (hχ' x.val).symm.trans (MonoidHom.mem_ker.mp (hJχ x.property))
    rw [← hRoot.autToPow_spec K x.val, hval, Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow hm.ne' hp.one_lt).ne', pow_one]
  have hEvaluation := exists_markedIntegralSquareEvaluationCharacter (K := K)
    (p ^ m) q (m * 2) (Nat.one_lt_pow hm.ne' hp.one_lt) hDivSquare
    π' s' hs' J hζ hFixed hS aJ
  obtain ⟨z, hz, hzAct⟩ := hEvaluation
  rw [haLift] at hz
  refine ⟨a, d, z, ha, hda, ?_, hdInv, hEval, haRoot, hz, hzAct⟩
  intro x hx
  apply hdKer x
  rwa [hKer]

end CharacteristicZero

end LocalField

end Field

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure Kp
local notation "Gp" => Gal(Ωp/Kp)
local notation "T" => TamePresentation.Carrier p

/-- The original prime-square API is the specialization of the integral actual
Kummer construction to `ℚ_p`; it preserves its given tame section and root. -/
theorem exists_padic_markedPrimeSquareEvaluationCharacter
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (hFixed : ∀ g : (markedPreimage π J : Subgroup Gp), (g : Gp) (ζ ^ p) = ζ ^ p)
    (hS : ∀ t : (J : Subgroup T), padicPrimeSquareCyclotomicCharacter hζ (s t.val) = 1)
    (a : (J : Subgroup T))
    (ν : ContinuousH1ZMod (p := p) (G := (markedPreimage π J : Subgroup Gp)))
    (_hν : ν (Additive.ofMul (markedTameSectionRestriction p π s hs J a)) = 1) :
    ∃ z : ContinuousH1ZMod (p := p ^ 2) (G := (markedPreimage π J : Subgroup Gp)),
      IsMarkedPrimeSquareEvaluationCharacter p (markedPreimage π J).toOpenSubgroup
        (markedTameSectionRestriction p π s hs J a) ζ z ∧
      ∀ (t : T) (g : (markedPreimage π J : Subgroup Gp)),
        z (Additive.ofMul (MulAut.conjNormal (s t) g)) =
          (padicPrimeSquareCyclotomicCharacter hζ (s t) : ZMod (p ^ 2)) *
            z (Additive.ofMul g) := by
  have hχ (g : Gp) : hζ.autToPow Kp g = padicPrimeSquareCyclotomicCharacter hζ g := by
    apply Units.ext
    apply ZMod.val_injective
    exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      ((hζ.autToPow_spec Kp g).trans (padicPrimeSquareCyclotomicCharacter_spec hζ g))
  obtain ⟨z, hz, hact⟩ := exists_markedIntegralSquareEvaluationCharacter p p 2
    (Fact.out : p.Prime).one_lt (Nat.dvd_refl (p ^ 2)) π s hs J hζ hFixed
    (fun t => (hχ (s t.val)).trans (hS t)) a
  refine ⟨z, hz, fun t g => ?_⟩
  rw [← hχ]
  exact hact t g

end JannsenWingberg.Arithmetic
