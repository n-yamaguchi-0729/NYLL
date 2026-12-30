/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionCyclotomicDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicDepthTransport
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicImageFromDepth
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Arithmetic.AbsoluteClosureWildTransport
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureTransport
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! # Exact cyclotomic depth in the original finite-extension separable closure -/

public section

namespace JannsenWingberg.CyclotomicMarking

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- Exact positive wild root depth and every higher finite cyclotomic image
hold in the original separable closure of the finite extension. The same
normalization prime is pulled back along the supplied field comparison. -/
theorem exists_padicFiniteExtensionClosureWild_depth_images (hp2 : 2 < p)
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
    let Psep : Subgroup Gal(SeparableClosure K/K) :=
      (actualNormalizationWildSubgroup 𝒪[K] K (SeparableClosure K) Qsep).map
        (actualNormalizationInertiaInclusion 𝒪[K] K (SeparableClosure K) Qsep).hom'
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ n) →
        ∀ g ∈ Psep, g ζ = ζ) ∧
      (∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        ∃ g ∈ Psep, g ζ ≠ ζ) ∧
      ∀ n (hsn : s + 1 ≤ n) (ζ : SeparableClosure K) (hζ : IsPrimitiveRoot ζ (p ^ n)),
        Psep.map (hζ.autToPow K) =
          (ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.le_trans (Nat.le_succ s) hsn))).ker := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK
    Qsep instMaxQsep Psep
  let PK : Subgroup Gal(Ωp/K) := (actualNormalizationWildSubgroup 𝒪[K] K Ωp QK).map
    (actualNormalizationInertiaInclusion 𝒪[K] K Ωp QK).hom'
  have : CharP (IsLocalRing.ResidueField 𝒪[K]) p := padicIntegerRing_residueCharP p K
  have hMapRaw := normalizationWild_closureTransport 𝒪[K] K (SeparableClosure K) p Ωp t QK
  have hMap : Psep.map (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom = PK :=
    hMapRaw
  have hDepth := exists_padicFiniteExtensionWild_depth_images p hp2 K Qp
  obtain ⟨s, hs, hFixed, hMoved, _⟩ := hDepth
  have hTransport := fixedRootDepth_closureTransport t Psep PK hMap p s hFixed hMoved
  refine ⟨s, hs, hTransport.1, hTransport.2, ?_⟩
  intro n hsn ζ hζ
  exact image_primePowerAutToPow_eq_kernel_of_fixed_depth hp2 Psep s n hs hsn
    (hTransport.1 s le_rfl) hTransport.2 hζ

end JannsenWingberg.CyclotomicMarking
