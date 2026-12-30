/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Arithmetic.ResidueLayerRepresentation
import Mathlib.Algebra.Module.ZMod
import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitDepth
import Nyll.JannsenWingberg.Arithmetic.ResidueLayerProjectivity
import Nyll.JannsenWingberg.FiniteAlgebra.ProjectiveTensor

/-! # Equivariance of the principal-unit graded comparison with power classes -/

public section

namespace LocalFieldTheory

open ClassFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped MonoidAlgebra ValuativeRel

private noncomputable def integerPrincipalUnitsGradeEquiv (L : Type*) [Field L] [ValuativeRel L]
    (i : ℕ) : PrincipalUnitsSuccQuot L i ≃*
      fieldPrincipalUnits L i ⧸
        (fieldPrincipalUnits L (i + 1)).subgroupOf (fieldPrincipalUnits L i) :=
  let f := integerUnitsToFieldUnits L
  let e : principalUnits L i ≃* fieldPrincipalUnits L i :=
    (principalUnits L i).equivMapOfInjective f (integerUnitsToFieldUnits_injective L)
  (principalUnitsSuccQuotConcreteEquiv L i).trans <|
    QuotientGroup.congr _ _ e (by
      ext u
      change (∃ v : principalUnits L i, v.val ∈ principalUnits L (i + 1) ∧ e v = u) ↔
        ∃ w : 𝒪[L]ˣ, w ∈ principalUnits L (i + 1) ∧ f w = u.val
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v.val, hv, rfl⟩
      · rintro ⟨w, hw, he⟩
        exact ⟨⟨w, principalUnits_succ_le L i hw⟩, hw, Subtype.ext he⟩)

private theorem integerPrincipalUnitsGradeEquiv_mk (L : Type*) [Field L] [ValuativeRel L]
    (i : ℕ) (u : principalUnits L i) :
    integerPrincipalUnitsGradeEquiv L i (principalUnitsSuccQuotMk L i u) =
      QuotientGroup.mk (⟨integerUnitsToFieldUnits L u.val, ⟨u.val, u.property, rfl⟩⟩ :
        fieldPrincipalUnits L i) := by
  rfl

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] (p : ℕ+)
  [ValuativeRel K] [ValuativeRel L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]

/-- The next term of the principal-unit power-class filtration inside the current term. -/
@[expose]
noncomputable def principalUnitPowerClassSuccessor (i : ℕ) :
    letI := powerClassZModModule L p
    Subrepresentation (principalUnitPowerClassSubrepresentation K L p i).toRepresentation := by
  letI := powerClassZModModule L p
  let S := principalUnitPowerClassSubrepresentation K L p i
  let T := principalUnitPowerClassSubrepresentation K L p (i + 1)
  exact ⟨T.toSubmodule.comap S.toSubmodule.subtype, fun σ _ hx => T.apply_mem_toSubmodule σ hx⟩

private noncomputable def powerClassGradeMulEquiv (i : ℕ) :
    letI := powerClassZModModule L p
    let S := principalUnitPowerClassSubrepresentation K L p i
    let D := principalUnitPowerClassSuccessor K L p i
    let C := (fieldPrincipalUnits L i).map (powerClass L p)
    let C' := (fieldPrincipalUnits L (i + 1)).map (powerClass L p)
    C ⧸ C'.subgroupOf C ≃* Multiplicative (S.toSubmodule ⧸ D.toSubmodule) := by
  intro S D C C'
  letI := powerClassZModModule L p
  let f : Additive C →+ S.toSubmodule :=
    { toFun := fun v => ⟨Additive.ofMul v.toMul.val, v.toMul.property⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  let q := AddMonoidHom.toMultiplicativeRight (D.toSubmodule.mkQ.toAddMonoidHom.comp f)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective D.toSubmodule y.toAdd
    exact ⟨⟨x.val.toMul, x.property⟩, congrArg Multiplicative.ofAdd hx⟩
  have hker : C'.subgroupOf C = q.ker := by
    ext x
    change x.val ∈ C' ↔ (Submodule.Quotient.mk (f (Additive.ofMul x)) :
      S.toSubmodule ⧸ D.toSubmodule) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    rfl
  exact QuotientGroup.liftEquiv _ hq hker

private theorem powerClassGradeMulEquiv_mk (i : ℕ)
    (v : (fieldPrincipalUnits L i).map (powerClass L p)) :
    letI := powerClassZModModule L p
    powerClassGradeMulEquiv K L p i (QuotientGroup.mk v) =
      Multiplicative.ofAdd
        ((principalUnitPowerClassSuccessor K L p i).toSubmodule.mkQ
          ⟨Additive.ofMul v.val, v.property⟩) := by
  rfl

private noncomputable def principalUnitPowerClassRepresentative (i : ℕ) (v : principalUnits L i) :
    letI := powerClassZModModule L p
    (principalUnitPowerClassSubrepresentation K L p i).toSubmodule :=
  ⟨Additive.ofMul (powerClass L p (integerUnitsToFieldUnits L v.val)),
    ⟨integerUnitsToFieldUnits L v.val, ⟨v.val, v.property, rfl⟩, rfl⟩⟩

variable [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharP 𝓀[L] (p : ℕ)]

/-- At a positive depth below the cutoff and prime to the residue characteristic, the original
principal-unit graded representation identifies with the graded representation on power classes. -/
noncomputable def principalUnitGradedPowerClassRepresentationEquiv {k i : ℕ} (hn : 1 ≤ i)
    (hp : (p : ℕ).Prime)
    (hprime : ((p : ℕ) : 𝒪[L]) ∈ (𝓂[L] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[L]))
    (hi : i < (p : ℕ) * k) (hpi : ¬ (p : ℕ) ∣ i) :
    letI := powerClassZModModule L p
    letI := principalUnitsSuccQuotZModModule L p i hn
    Representation.Equiv (principalUnitsSuccQuotZModRepresentation K L p i hn)
      (principalUnitPowerClassSuccessor K L p i).quotient := by
  letI := powerClassZModModule L p
  letI := principalUnitsSuccQuotZModModule L p i hn
  letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L i
  let S := principalUnitPowerClassSubrepresentation K L p i
  let D := principalUnitPowerClassSuccessor K L p i
  let eMul := (integerPrincipalUnitsGradeEquiv L i).trans
    ((principalUnitGradedPowerClassEquiv L p hp hprime hi hpi).trans
      (powerClassGradeMulEquiv K L p i))
  let eAdd : Additive (PrincipalUnitsSuccQuot L i) ≃+ (S.toSubmodule ⧸ D.toSubmodule) :=
    eMul.toAdditive
  let f := eAdd.toAddMonoidHom.toZModLinearMap (p : ℕ)
  have hrep (v : principalUnits L i) :
      f (Additive.ofMul (principalUnitsSuccQuotMk L i v)) =
        D.toSubmodule.mkQ (principalUnitPowerClassRepresentative K L p i v) := by
    change Multiplicative.toAdd (eMul (principalUnitsSuccQuotMk L i v)) = _
    simp only [eMul, MulEquiv.trans_apply, integerPrincipalUnitsGradeEquiv_mk,
      principalUnitGradedPowerClassEquiv_mk, powerClassGradeMulEquiv_mk]
    rfl
  refine Representation.Equiv.mk (LinearEquiv.ofBijective f eAdd.bijective)
    (fun σ => LinearMap.ext fun x => ?_)
  change f (principalUnitsSuccQuotZModRepresentation K L p i hn σ x) = D.quotient σ (f x)
  obtain ⟨v, hv⟩ := principalUnitsSuccQuotMk_surjective L i x.toMul
  have hx : Additive.ofMul (principalUnitsSuccQuotMk L i v) = x := congrArg Additive.ofMul hv
  rw [← hx]
  let w := galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure K L i σ v
  have hσ :
      principalUnitsSuccQuotZModRepresentation K L p i hn σ
        (Additive.ofMul (principalUnitsSuccQuotMk L i v)) =
      Additive.ofMul (principalUnitsSuccQuotMk L i w) := by
    rw [principalUnitsSuccQuotZModRepresentation_apply,
      galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure_smul]
    exact congrArg Additive.ofMul
      (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure_apply K L i σ v)
  rw [hσ, hrep, hrep]
  change (Submodule.Quotient.mk (principalUnitPowerClassRepresentative K L p i w) :
      S.toSubmodule ⧸ D.toSubmodule) =
    D.quotient σ (Submodule.Quotient.mk (principalUnitPowerClassRepresentative K L p i v))
  have hq : D.quotient σ (Submodule.Quotient.mk (principalUnitPowerClassRepresentative K L p i v)) =
      Submodule.Quotient.mk
        (S.toRepresentation σ (principalUnitPowerClassRepresentative K L p i v)) :=
    Subrepresentation.quotient_apply_mk D σ _
  rw [hq]
  apply congrArg D.toSubmodule.mkQ
  apply Subtype.ext
  change Additive.ofMul (powerClass L p (integerUnitsToFieldUnits L w.val)) =
    powerClassRepresentation K L p σ
      (Additive.ofMul (powerClass L p (integerUnitsToFieldUnits L v.val)))
  have hfield : integerUnitsToFieldUnits L w.val =
      Units.mapEquiv σ.toRingEquiv.toMulEquiv (integerUnitsToFieldUnits L v.val) := by
    rw [galoisGroupPrincipalUnitsMapEquivOfIsIntegralClosure_apply]
    exact LocalClassFieldTheory.integerUnitsToFieldUnits_galoisGroup_equivariant K L σ v.val
  rw [powerClassRepresentation_apply, hfield]

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K L] [IsGalois K L]

/-- A positive principal-unit power-class layer below the cutoff and prime to the residue
characteristic is projective over the prime-field group algebra of a tame extension. -/
theorem principalUnitGradedPowerClass_projective_of_tame {k i : ℕ} (hn : 1 ≤ i)
    (hp : (p : ℕ).Prime)
    (hprime : ((p : ℕ) : 𝒪[L]) ∈ (𝓂[L] ^ (((p : ℕ) - 1) * k) : Ideal 𝒪[L]))
    (hi : i < (p : ℕ) * k) (hpi : ¬ (p : ℕ) ∣ i)
    (hTame : ¬ (p : ℕ) ∣ (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K]) :
    letI := powerClassZModModule L p
    Module.Projective (ZMod (p : ℕ))[Gal(L/K)]
      (principalUnitPowerClassSuccessor K L p i).quotient.asModule := by
  let := powerClassZModModule L p
  let := principalUnitsSuccQuotZModModule L p i hn
  have : Fact (p : ℕ).Prime := ⟨hp⟩
  have : Module.Projective (ZMod (p : ℕ))[Gal(L/K)]
      (principalUnitsSuccQuotZModRepresentation K L p i hn).asModule :=
    principalUnitsSuccQuot_projective_of_prime_not_dvd_ramification K L p i hn hTame
  let e := principalUnitGradedPowerClassRepresentationEquiv K L p hn hp hprime hi hpi
  exact JannsenWingberg.projective_of_intertwining_retract
    (U₁ := _ ⧸ (principalUnitPowerClassSuccessor K L p i).toSubmodule)
    (U₂ := Additive (PrincipalUnitsSuccQuot L i))
    (ρ := (principalUnitPowerClassSuccessor K L p i).quotient)
    (σ := principalUnitsSuccQuotZModRepresentation K L p i hn)
    e.symm.toIntertwiningMap e.toIntertwiningMap e.apply_symm_apply

end LocalFieldTheory
