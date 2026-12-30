/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionWildTopology
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Arithmetic.AbsoluteClosureWildTransport
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureTransport
public import Nyll.ProCGroups.Topologies.ContinuousQuotientEquiv
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! # The original finite-extension tame quotient under the same closure comparison -/

public section

namespace JannsenWingberg

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The same field comparison preserves the original wild subgroups and
descends to a continuous equivalence of their literal tame quotients. Both
wild subgroups are the original normalization-defined images, and the
quotient equivalence commutes with their specified projections on every
representative. -/
theorem exists_padicFiniteExtensionTameClosureTransport
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    [Algebra K Ωp] [IsScalarTower Kp K Ωp]
    (Qp : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Qp.IsMaximal]
    (t : SeparableClosure K ≃ₐ[K] Ωp) :
    let _ : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
    let _ : Algebra.IsIntegral ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra_isIntegral p K
    let _ : IsScalarTower ℤ_[p] 𝒪[K] Ωp := padicIntegerRingAlgebra_isScalarTower p K Ωp
    let _ : IsGalois K Ωp := IsGalois.tower_top_of_isGalois Kp K Ωp
    let QK : Ideal (normalizationCommAlgCat 𝒪[K] Ωp).carrier :=
      Qp.comap (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
    let _ : QK.IsMaximal := (inferInstance : Qp.IsMaximal).comap_bijective
      (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
      (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).bijective
    let Qsep : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      QK.comap (t.restrictScalars 𝒪[K]).mapIntegralClosure.toRingHom
    let _ : Qsep.IsMaximal := (inferInstance : QK.IsMaximal).comap_bijective
      (t.restrictScalars 𝒪[K]).mapIntegralClosure.toRingHom
      (t.restrictScalars 𝒪[K]).mapIntegralClosure.bijective
    let PK : Subgroup Gal(Ωp/K) := (actualNormalizationWildSubgroup 𝒪[K] K Ωp QK).map
      (actualNormalizationInertiaInclusion 𝒪[K] K Ωp QK).hom'
    let Psep : Subgroup Gal(SeparableClosure K/K) :=
      (actualNormalizationWildSubgroup 𝒪[K] K (SeparableClosure K) Qsep).map
        (actualNormalizationInertiaInclusion 𝒪[K] K (SeparableClosure K) Qsep).hom'
    let e := KummerTheory.galoisClosureTransport t
    ∃ hK : PK.Normal, ∃ hSep : Psep.Normal,
      let _ : PK.Normal := hK
      let _ : Psep.Normal := hSep
      Psep.map e.toMulEquiv.toMonoidHom = PK ∧
      IsClosed (PK : Set Gal(Ωp/K)) ∧ IsClosed (Psep : Set Gal(SeparableClosure K/K)) ∧
      ∃ eTame : (Gal(SeparableClosure K/K) ⧸ Psep) ≃ₜ* (Gal(Ωp/K) ⧸ PK),
        ∀ g : Gal(SeparableClosure K/K),
          eTame (QuotientGroup.mk' Psep g) = QuotientGroup.mk' PK (e g) := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK
    Qsep instMaxQsep PK Psep e
  have hProperties := padicFiniteExtensionWildSubgroup_eq_comap_normal_closed p K Qp
  have hNormalK : PK.Normal := hProperties.2.1
  have hClosedK : IsClosed (PK : Set Gal(Ωp/K)) := hProperties.2.2
  have : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  have hWildRaw := normalizationWild_closureTransport 𝒪[K] K (SeparableClosure K) p Ωp t QK
  have hWild : Psep.map e.toMulEquiv.toMonoidHom = PK := hWildRaw
  have hMapComap : (PK.comap e.toMulEquiv.toMonoidHom).map e.toMulEquiv.toMonoidHom = PK :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective PK
  have hSourceEq : Psep = PK.comap e.toMulEquiv.toMonoidHom :=
    Subgroup.map_injective e.injective (hWild.trans hMapComap.symm)
  have hNormalSep : Psep.Normal := by
    rw [hSourceEq]
    exact hNormalK.comap e.toMulEquiv.toMonoidHom
  have hClosedSep : IsClosed (Psep : Set Gal(SeparableClosure K/K)) := by
    rw [hSourceEq]
    change IsClosed (e ⁻¹' (PK : Set Gal(Ωp/K)))
    exact hClosedK.preimage e.continuous_toFun
  refine ⟨hNormalK, hNormalSep, ?_⟩
  intro instNormalK instNormalSep
  refine ⟨hWild, hClosedK, hClosedSep,
    ProCGroups.QuotientGroup.congrₜ Psep PK e hWild, ?_⟩
  intro g
  exact ProCGroups.QuotientGroup.congrₜ_mk Psep PK e hWild g

end JannsenWingberg
