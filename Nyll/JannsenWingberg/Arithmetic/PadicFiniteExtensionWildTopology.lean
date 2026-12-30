/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionWild
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! # Closed normality of the original finite-extension wild subgroup -/

public section

namespace JannsenWingberg

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The original wild subgroup over the given finite extension is the
literal inverse image of the p-adic wild subgroup under scalar restriction.
Consequently that same original subgroup is closed and normal. -/
theorem padicFiniteExtensionWildSubgroup_eq_comap_normal_closed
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
    let PK : Subgroup Gal(Ωp/K) := (actualNormalizationWildSubgroup 𝒪[K] K Ωp QK).map
      (actualNormalizationInertiaInclusion 𝒪[K] K Ωp QK).hom'
    let res : Gal(Ωp/K) →* Gal(Ωp/Kp) := AlgEquiv.restrictScalarsHom Kp
    PK = (ArithmeticTame.padicWildSubgroup p Qp).comap res ∧
      PK.Normal ∧ IsClosed (PK : Set Gal(Ωp/K)) := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK PK res
  have hres : Function.Injective res := by
    intro σ τ hστ
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun g : Gal(Ωp/Kp) => g x) hστ
  have hMap : PK.map res = ArithmeticTame.padicWildSubgroup p Qp ⊓ res.range :=
    (Subgroup.map_map (actualNormalizationWildSubgroup 𝒪[K] K Ωp QK) res
      (actualNormalizationInertiaInclusion 𝒪[K] K Ωp QK).hom').trans
        (padicFiniteExtensionWildSubgroup_map_eq_inf p K Qp)
  have hComap : ((ArithmeticTame.padicWildSubgroup p Qp).comap res).map res =
      ArithmeticTame.padicWildSubgroup p Qp ⊓ res.range :=
    (Subgroup.map_comap_eq (f := res) (ArithmeticTame.padicWildSubgroup p Qp)).trans
      (inf_comm res.range (ArithmeticTame.padicWildSubgroup p Qp))
  have hEq : PK = (ArithmeticTame.padicWildSubgroup p Qp).comap res :=
    Subgroup.map_injective hres (hMap.trans hComap.symm)
  refine ⟨hEq, ?_, ?_⟩
  · rw [hEq]
    exact (ArithmeticTame.padicWildSubgroup_normal p Qp).comap res
  · rw [hEq]
    change IsClosed (res ⁻¹' (ArithmeticTame.padicWildSubgroup p Qp : Set Gal(Ωp/Kp)))
    exact (ArithmeticTame.padicWildSubgroup_isClosed p Qp).preimage
      (InfiniteGalois.restrictScalarsHom_continuous Kp K Ωp)

end JannsenWingberg
