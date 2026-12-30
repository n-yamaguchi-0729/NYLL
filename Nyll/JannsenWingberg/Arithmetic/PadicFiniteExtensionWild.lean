/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Arithmetic.IntegralBaseWildIntersection
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaDecomposition
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Nyll.SchemeTheory.RingTheory.Ramification.NormalizationResidueSequence
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.CharP.Algebra

/-! # Original wild inertia of a finite p-adic extension in the same closure -/

public section

namespace JannsenWingberg

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- For the original extended valuation and the original embedding into
the p-adic separable closure, wild scalar restriction is exactly the
intersection with the p-adic wild subgroup. The finite extension is not
required to be normal, and the normalization prime is the canonical comap. -/
theorem padicFiniteExtensionWildSubgroup_map_eq_inf
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    [Algebra K Ωp] [IsScalarTower Kp K Ωp]
    (Qp : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Qp.IsMaximal] :
    let _ : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
    let _ : Algebra.IsIntegral ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra_isIntegral p K
    let _ : IsScalarTower ℤ_[p] 𝒪[K] Ωp := padicIntegerRingAlgebra_isScalarTower p K Ωp
    let _ : IsGalois K Ωp := IsGalois.tower_top_of_isGalois Kp K Ωp
    let QK : Ideal (normalizationCommAlgCat 𝒪[K] Ωp).carrier :=
      Qp.comap (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
    let _ : QK.IsMaximal := (inferInstance : Qp.IsMaximal).comap_bijective
      (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
      (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).bijective
    (actualNormalizationWildSubgroup 𝒪[K] K Ωp QK).map
        ((AlgEquiv.restrictScalarsHom Kp : Gal(Ωp/K) →* Gal(Ωp/Kp)).comp
          (actualNormalizationInertiaInclusion 𝒪[K] K Ωp QK).hom') =
      ArithmeticTame.padicWildSubgroup p Qp ⊓
        (AlgEquiv.restrictScalarsHom Kp : Gal(Ωp/K) →* Gal(Ωp/Kp)).range := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK
  let eResidue := PadicInt.residueField (p := p)
  have : CharP (IsLocalRing.ResidueField ℤ_[p]) p :=
    eResidue.toRingHom.charP eResidue.injective p
  have : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  have hWild := integralBaseWildSubgroup_map_eq_inf ℤ_[p] 𝒪[K] Kp K Ωp p Qp
  have hInclusion :
      (actualNormalizationInertiaInclusion ℤ_[p] Kp Ωp Qp).hom' =
        (normalizationDecompositionInclusion ℤ_[p] Kp Ωp Qp).comp
          (actualNormalizationInertiaToDecomposition ℤ_[p] Kp Ωp Qp) := by
    apply MonoidHom.ext
    intro σ
    rfl
  have hBase :
      (actualNormalizationWildSubgroup ℤ_[p] Kp Ωp Qp).map
        (actualNormalizationInertiaInclusion ℤ_[p] Kp Ωp Qp).hom' =
        ArithmeticTame.padicWildSubgroup p Qp :=
    (congrArg (fun f : (actualNormalizationInertiaGroup ℤ_[p] Kp Ωp Qp).carrier →*
        Gal(Ωp/Kp) => (actualNormalizationWildSubgroup ℤ_[p] Kp Ωp Qp).map f)
      hInclusion).trans
        (Subgroup.map_map (actualNormalizationWildSubgroup ℤ_[p] Kp Ωp Qp)
          (normalizationDecompositionInclusion ℤ_[p] Kp Ωp Qp)
          (actualNormalizationInertiaToDecomposition ℤ_[p] Kp Ωp Qp)).symm
  exact hWild.trans (congrArg (fun S : Subgroup Gal(Ωp/Kp) =>
    S ⊓ (AlgEquiv.restrictScalarsHom Kp : Gal(Ωp/K) →* Gal(Ωp/Kp)).range) hBase)

end JannsenWingberg
