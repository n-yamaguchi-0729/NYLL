/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeStalkDecompositionEquivariance
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkDVR
public import Nyll.EtaleFundamentalGroups.StrictHenselian.NormalizationPrimeStalkFieldTower
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Nyll.EtaleFundamentalGroups.StrictHenselian.EquivariantHenselianCompletionField

/-! # The completed strict stalk at the original normalization prime -/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing EtaleFundamentalGroups.Inertia
open scoped Pointwise
open ValuationTheory.DiscreteValuationField

namespace EtaleFundamentalGroups.StrictHenselian

universe u v
attribute [local instance] normalizationInertiaImageAction

/-- The actual normalization prime determines an equivariant comparison
between its strict-stalk completion and the original separable closure. -/
theorem exists_normalizationPrime_equivariant_completionField
    (A L : Type u) (K : Type v)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra A L] [Algebra K L] [IsScalarTower A K L] [IsGalois K L] [IsSepClosed L]
    (Q : Ideal (integralClosure A L)) [Q.IsMaximal]
    (σ : MulAction.stabilizer Gal(L/K) Q) :
    let _ : Algebra.IsAlgebraic A L :=
      (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := L)).mpr inferInstance
    let _ : FaithfulSMul A L :=
      (Module.isTorsionFree_iff_faithfulSMul (R := A) (A := L)).mp
        (Module.IsTorsionFree.trans_faithfulSMul A K L)
    let S := Localization.AtPrime Q
    let _ : HenselianLocalRing S :=
      (integralClosure_primeLocalization_strictHenselian_of_algebraic A L Q).1
    let _ : IsSepClosed (ResidueField S) :=
      (integralClosure_primeLocalization_strictHenselian_of_algebraic A L Q).2
    let φ := (residue S).comp (integralClosurePrimeBaseMap A L Q)
    let _ : IsLocalHom φ := normalizationResiduePoint_isLocalHom A L Q
    let D := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let F := FractionRing D
    let i := geometricStalkFractionToNormalizationField A L Q
    let _ : Algebra F L := i.toAlgebra
    let _ : IsDiscreteValuationRing D := geometricStalk_isDiscreteValuationRing φ
    let δ := ResidueField.mapEquiv
      (SchemeTheory.stabilizerLocalizationRingEquiv (integralClosure A L) Gal(L/K) Q σ)
    ∃ (E : D ≃+* D),
      (∀ a : A, E (geometricStalkStructureMap φ a) = geometricStalkStructureMap φ a) ∧
      (∀ d : D, geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) (E d) =
        δ (geometricStalkEvaluation (Spec.map (CommRingCat.ofHom φ)) d)) ∧
      let V := henselianDVFOfFractionRing D F
      let ρ : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv E
      let τ := V.toDVF.completionRingEquiv V.toDVF ρ (dvr_fractionRingEquiv_isEquiv D F E)
      ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω)
        (f : V.valuation.Completion →+* Ω) (g : L →+* Ω) (a : Ω ≃+* Ω),
        f.comp (algebraMap F V.valuation.Completion) = g.comp i ∧
        a.toRingHom.comp f = f.comp τ.toRingHom ∧
        a.toRingHom.comp g = g.comp σ.val.toRingHom := by
  intro alg faith S hS hRes φ hφ D F i aFL hD δ
  let _ : Algebra K F := (normalizationStalkFractionBaseMap A K L Q).toAlgebra
  let _ : IsScalarTower K F L := normalizationStalkFractionField_isScalarTower A K L Q
  have : IsSepClosure F L := normalizationStalkFractionField_isSepClosure A K L Q
  obtain ⟨E, hbase, hres, hE⟩ :=
    exists_normalizationPrimeStalkEquiv_intertwines_decomposition A K L Q σ
  let _ : Algebra D L := (i.comp (algebraMap D F)).toAlgebra
  let _ : IsScalarTower D F L := IsScalarTower.of_algebraMap_eq' rfl
  have hσ : σ.val.toRingHom.comp (algebraMap D L) =
      (algebraMap D L).comp E.toRingHom :=
    RingHom.ext fun x => (hE x).symm
  refine ⟨E, hbase, hres, ?_⟩
  exact exists_equivariant_completionField_of_henselianDVR D F L E σ.val.toRingEquiv hσ

end EtaleFundamentalGroups.StrictHenselian
