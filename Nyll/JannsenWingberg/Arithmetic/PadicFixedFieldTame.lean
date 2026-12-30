/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionTopology
public import Nyll.ValuedFieldTheory.LocalField.Padic.NonarchimedeanLocalField
import Nyll.JannsenWingberg.Arithmetic.PadicResidueCharacteristic
import Nyll.EtaleFundamentalGroups.Inertia.Tame.FiniteCoverCriterion
import Nyll.EtaleFundamentalGroups.Inertia.FiniteNormalizationDedekind
import StacksFrontier.RingTheory.DiscreteValuationRing.EppRamificationTransport
import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.PadicValuationComparison
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteExtensionCompleteDVF

/-! # Tame ramification of finite fixed fields of the p-adic wild group -/

public section

namespace JannsenWingberg.ArithmeticTame

open CategoryTheory EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open LocalFieldTheory LocalFieldTheory.DiscreteValuationField.Examples.Qp SchemeTheory
open scoped ValuativeRel

universe u v w

attribute [local instance] Ideal.Quotient.field

private theorem finiteStage_normalization_ramificationIdx_coprime
    (A : Type u) (K : Type v) (Ω : Type w)
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
    [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
    (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    (E : FiniteGaloisIntermediateField K Ω)
    (hWild : LocalTame.wildSubgroup A K Ω Q ≤ E.toIntermediateField.fixingSubgroup) :
    p.Coprime ((finiteAbsoluteNormalizationPrime A K Ω Q E).ramificationIdx A) := by
  have hWildE : actualFiniteWildSubgroup A K Ω Q E = ⊥ := by
    apply (actualNormalizationWild_fixes_embeddings_iff A K Ω Q E).mp
    intro σ
    apply (normalField_embeddings_fixed_iff E.toIntermediateField σ.val.val).mpr
    have hσ : σ.val.val ∈ LocalTame.wildSubgroup A K Ω Q :=
      ⟨σ.val, σ.property, rfl⟩
    change σ.val.val ∈ (AlgEquiv.restrictNormalHom E).ker
    rw [E.toIntermediateField.restrictNormalHom_ker]
    exact hWild hσ
  let B := finiteAbsoluteNormalizationAlgebra A K Ω E
  let C := finiteLevelFieldAlgebra A K Ω E
  let q : Ideal B.carrier := finiteAbsoluteNormalizationPrime A K Ω Q E
  have : q.IsMaximal := actualFiniteNormalizationPrime_isMaximal A K Ω Q E
  have : q.LiesOver (IsLocalRing.maximalIdeal A) :=
    subalgebraNormalizationPrime_liesOver_maximalIdeal
      (finiteLevelNormalizationSubalgebra A K Ω E) Q
  have : IsDedekindDomain B.carrier :=
    finiteAbsoluteNormalizationAlgebra_isDedekindDomain A K Ω E
  have : Module.Finite A B.carrier :=
    nativeNormalization_finite A K C (Field.toIsField C.carrier)
  have : Module.IsTorsionFree A B.carrier :=
    nativeFieldNormalization_isTorsionFree A K C.carrier
  have : IsGaloisGroup (B.carrier ≃ₐ[A] B.carrier) A B.carrier :=
    nativeFieldNormalization_isGaloisGroup A K C.carrier
  exact ((finiteIdealWildSubgroup_eq_bot_iff_coprime_and_isSeparable A B.carrier q
    (finiteAbsoluteNormalizationPrime_ne_bot A K Ω Q E) p).mp hWildE).1

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Ap" => ℤ_[p]
local notation "Gp" => Gal(Ωp/Kp)

private noncomputable def padicIntEquivNativeIntegers : Ap ≃+* 𝒪[Kp] :=
  (padicIntEquivValuationSubring p).trans
    (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      ((Valuation.isEquiv_iff_valuationSubring _ _).mp
        (padicDVRValuation_isEquiv_valuativeRelValuation p))))

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier)
  [Q.IsMaximal]

private theorem padicFiniteStage_normalization_ramificationIdx_coprime
    (E : FiniteGaloisIntermediateField Kp Ωp)
    (hWild : padicWildSubgroup p Q ≤ E.toIntermediateField.fixingSubgroup) :
    p.Coprime ((finiteAbsoluteNormalizationPrime Ap Kp Ωp Q E).ramificationIdx Ap) := by
  let e := padicIntResidueFieldEquivZMod p
  have : CharP (IsLocalRing.ResidueField Ap) p := e.toRingHom.charP e.injective p
  apply finiteStage_normalization_ramificationIdx_coprime Ap Kp Ωp Q p E
  intro σ hσ
  obtain ⟨τ, hτ, rfl⟩ := hσ
  apply hWild
  exact ⟨actualNormalizationInertiaToDecomposition Ap Kp Ωp Q τ, ⟨τ, hτ, rfl⟩, rfl⟩

private theorem padicNative_ramificationIdx_eq_integralClosure
    (F : Type) [Field F] [ValuativeRel F] [Algebra Kp F] [Algebra Ap F]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation F)]
    [hClosure : IsIntegralClosure 𝒪[F] 𝒪[Kp] F]
    (q : Ideal (integralClosure Ap F)) [q.IsMaximal]
    (hBase :
      (algebraMap 𝒪[Kp] F).comp (padicIntEquivNativeIntegers p).toRingHom = algebraMap Ap F) :
    (𝓂[F] : Ideal 𝒪[F]).ramificationIdx 𝒪[Kp] = q.ramificationIdx Ap := by
  let eA := padicIntEquivNativeIntegers p
  let B := integralClosure Ap F
  let C := integralClosure 𝒪[Kp] F
  let eIC : B ≃+* C :=
    { toFun := fun z => ⟨z.val, (eA.isIntegral_iff hBase z.val).mp z.property⟩
      invFun := fun z => ⟨z.val, (eA.isIntegral_iff hBase z.val).mpr z.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl
      map_add' _ _ := rfl }
  let eVal : C ≃ₐ[𝒪[Kp]] 𝒪[F] := IsIntegralClosure.equiv 𝒪[Kp] C F 𝒪[F]
  let eB := eIC.trans eVal.toRingEquiv
  have hB (z : B) : (eB z : F) = z.val :=
    IsIntegralClosure.algebraMap_equiv 𝒪[Kp] C F 𝒪[F] (eIC z)
  have hcompat : eB.toRingHom.comp (algebraMap Ap B) =
      (algebraMap 𝒪[Kp] 𝒪[F]).comp eA.toRingHom := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change (eB (algebraMap Ap B x) : F) = (algebraMap 𝒪[Kp] 𝒪[F] (eA x) : F)
    rw [hB]
    change algebraMap Ap F x = algebraMap 𝒪[Kp] F (eA x)
    exact (DFunLike.congr_fun hBase x).symm
  have hm : (q.map eB.toRingHom).IsMaximal :=
    Ideal.IsMaximal.map_bijective eB.toRingHom eB.bijective ‹q.IsMaximal›
  have he := (Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx_map
    eA eB (fun x ↦ (DFunLike.congr_fun hcompat x).symm) q).symm
  change (q.map eB.toRingHom).ramificationIdx 𝒪[Kp] = q.ramificationIdx Ap at he
  rw [IsLocalRing.eq_maximalIdeal hm] at he
  exact he

private theorem padicFiniteStage_ramificationIdx_eq_normalization
    (E : FiniteGaloisIntermediateField Kp Ωp) [ValuativeRel E]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation E)]
    [hClosure : IsIntegralClosure 𝒪[E] 𝒪[Kp] E] :
    (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp] =
      (finiteAbsoluteNormalizationPrime Ap Kp Ωp Q E).ramificationIdx Ap := by
  let q : Ideal (integralClosure Ap E) := finiteAbsoluteNormalizationPrime Ap Kp Ωp Q E
  have : q.IsMaximal := actualFiniteNormalizationPrime_isMaximal Ap Kp Ωp Q E
  exact padicNative_ramificationIdx_eq_integralClosure p (E : Type) (hClosure := hClosure) q rfl

/-- A finite normal p-adic subfield fixed by the original wild group has prime-to-p
ramification for its native integral-closure valuation. -/
theorem padicFiniteStage_ramificationIdx_not_dvd
    (E : FiniteGaloisIntermediateField Kp Ωp) [vE : ValuativeRel E]
    [hExt : Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation E)]
    [hClosure : IsIntegralClosure 𝒪[E] 𝒪[Kp] E]
    (hWild : padicWildSubgroup p Q ≤ E.toIntermediateField.fixingSubgroup) :
    ¬ p ∣ (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp] := by
  rw [padicFiniteStage_ramificationIdx_eq_normalization p Q E (hClosure := hClosure)]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (padicFiniteStage_normalization_ramificationIdx_coprime p Q E hWild)

/-- The canonical spectral valuation on a finite p-adic subfield fixed by wild inertia
has ramification index prime to p. -/
theorem padicFiniteStage_spectral_ramificationIdx_not_dvd
    (E : FiniteGaloisIntermediateField Kp Ωp)
    (hWild : padicWildSubgroup p Q ≤ E.toIntermediateField.fixingSubgroup) :
    letI := finiteExtensionSpectralValuativeRel Kp E
    letI := finiteExtensionSpectralValuation_hasExtension Kp E
    ¬ p ∣ (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp] := by
  let nE : NontriviallyNormedField (E : Type) := finiteExtensionSpectralNormedField Kp E
  let vE : ValuativeRel (E : Type) := finiteExtensionSpectralValuativeRel Kp E
  have hLocal : IsNonarchimedeanLocalField (E : Type) :=
    finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
  have hExt : Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension Kp E
  have hClosure : IsIntegralClosure 𝒪[E] 𝒪[Kp] (E : Type) :=
    localCompleteDVF_integerRing_isIntegralClosure Kp (E : Type)
  exact padicFiniteStage_ramificationIdx_not_dvd p Q E
    (vE := vE) (hExt := hExt) (hClosure := hClosure) hWild

/-- The fixed field of an open normal subgroup containing the original wild group is a
finite Galois extension with prime-to-p ramification for its spectral valuation. -/
theorem exists_padicOpenNormalFixedField_spectral_ramificationIdx_not_dvd
    (H : OpenNormalSubgroup Gp) (hWild : padicWildSubgroup p Q ≤ (H : Subgroup Gp)) :
    ∃ E : FiniteGaloisIntermediateField Kp Ωp,
      E.toIntermediateField = IntermediateField.fixedField (H : Subgroup Gp) ∧
        (letI := finiteExtensionSpectralValuativeRel Kp E
         letI := finiteExtensionSpectralValuation_hasExtension Kp E
         ¬ p ∣ (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[Kp]) := by
  let Hc : ClosedSubgroup Gp := ⟨(H : Subgroup Gp), H.toOpenSubgroup.isClosed⟩
  let L := IntermediateField.fixedField Hc.toSubgroup
  have hFix : L.fixingSubgroup = (H : Subgroup Gp) :=
    InfiniteGalois.fixingSubgroup_fixedField Hc
  have hFinite : FiniteDimensional Kp L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [hFix]; exact H.toOpenSubgroup.isOpen)
  have hGalois : IsGalois Kp L :=
    (InfiniteGalois.normal_iff_isGalois L).mp (by rw [hFix]; exact H.isNormal')
  let E : FiniteGaloisIntermediateField Kp Ωp :=
    { toIntermediateField := L, finiteDimensional := hFinite, isGalois := hGalois }
  have hWildE : padicWildSubgroup p Q ≤ E.toIntermediateField.fixingSubgroup := by
    change padicWildSubgroup p Q ≤ L.fixingSubgroup
    rwa [hFix]
  exact ⟨E, rfl, padicFiniteStage_spectral_ramificationIdx_not_dvd p Q E hWildE⟩

/-- In the original finite p-adic extension, a finite normal field fixed by
the literal wild subgroup is tame over that same base. The residue characteristic
and comparison with its native integer ring are derived from the given fields. -/
theorem padicFiniteExtensionStage_ramificationIdx_not_dvd
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Algebra ℚ_[p] K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (QK : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [QK.IsMaximal]
    (E : FiniteGaloisIntermediateField K (SeparableClosure K))
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation E)]
    (hWild : LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) QK ≤
      E.toIntermediateField.fixingSubgroup) :
    ¬ p ∣ (𝓂[E] : Ideal 𝒪[E]).ramificationIdx 𝒪[K] := by
  have : CharP 𝓀[K] p := charP_residue_of_padicValuationExtension p K
  let : IsScalarTower 𝒪[K] 𝒪[E] E :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation K) (vA := ValuativeRel.valuation E)
  have : IsIntegralClosure 𝒪[E] 𝒪[K] E :=
    localCompleteDVF_integerRing_isIntegralClosure K E
  let qE : Ideal (integralClosure 𝒪[K] E) :=
    finiteAbsoluteNormalizationPrime 𝒪[K] K (SeparableClosure K) QK E
  have : qE.IsMaximal :=
    actualFiniteNormalizationPrime_isMaximal 𝒪[K] K (SeparableClosure K) QK E
  let e : integralClosure 𝒪[K] E ≃ₐ[𝒪[K]] 𝒪[E] :=
    IsIntegralClosure.equiv 𝒪[K] (integralClosure 𝒪[K] E) E 𝒪[E]
  have hMax : (qE.map e.toRingEquiv.toRingHom).IsMaximal :=
    Ideal.IsMaximal.map_bijective e.toRingEquiv.toRingHom e.bijective ‹qE.IsMaximal›
  have hRam := (Stacks.DiscreteValuationRing.EppLevelInduction.ramificationIdx_map
    (RingEquiv.refl 𝒪[K]) e.toRingEquiv (fun x ↦ (e.commutes x).symm) qE).symm
  change (qE.map e.toRingEquiv.toRingHom).ramificationIdx 𝒪[K] = qE.ramificationIdx 𝒪[K] at hRam
  rw [IsLocalRing.eq_maximalIdeal hMax] at hRam
  rw [hRam]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp
    (finiteStage_normalization_ramificationIdx_coprime
      𝒪[K] K (SeparableClosure K) QK p E hWild)

end JannsenWingberg.ArithmeticTame
