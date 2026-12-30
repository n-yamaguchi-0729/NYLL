/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionWild
public import Nyll.JannsenWingberg.Arithmetic.FiniteExtensionGaloisIndex
public import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicDepthImages
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicImageRestriction

/-! # Exact cyclotomic depth and images of the original finite-extension wild group -/

public section

namespace JannsenWingberg.CyclotomicMarking

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The original wild subgroup of a finite p-adic extension has a positive
fixed-root depth and the full principal-unit image at every higher finite level.
The original valuation, common closure and normalization prime are retained. -/
theorem exists_padicFiniteExtensionWild_depth_images (hp2 : 2 < p)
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
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ ζ : Ωp, IsPrimitiveRoot ζ (p ^ n) → ∀ g ∈ PK, g ζ = ζ) ∧
      (∃ ζ : Ωp, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧ ∃ g ∈ PK, g ζ ≠ ζ) ∧
      ∀ n (hsn : s + 1 ≤ n) (ζ : Ωp) (hζ : IsPrimitiveRoot ζ (p ^ n)),
        PK.map (hζ.autToPow K) =
          (ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.le_trans (Nat.le_succ s) hsn))).ker := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK PK
  let res : Gal(Ωp/K) →* Gal(Ωp/Kp) := AlgEquiv.restrictScalarsHom Kp
  let U := res.range
  have hMap : PK.map res = ArithmeticTame.padicWildSubgroup p Qp ⊓ U :=
    (Subgroup.map_map (actualNormalizationWildSubgroup 𝒪[K] K Ωp QK) res
      (actualNormalizationInertiaInclusion 𝒪[K] K Ωp QK).hom').trans
        (padicFiniteExtensionWildSubgroup_map_eq_inf p K Qp)
  have hU : U.index ≠ 0 :=
    (finiteExtension_restrictScalars_index Kp K Ωp).2.index_ne_zero
  obtain ⟨s, hs, hFixed, hMoved, hImages⟩ :=
    exists_padicWild_intersection_depth_images hp2 Qp U hU
  refine ⟨s, hs, ?_, ?_, ?_⟩
  · intro n hn ζ hζ g hg
    have hgMap : res g ∈ PK.map res := ⟨g, hg, rfl⟩
    have hgBase : res g ∈ ArithmeticTame.padicWildSubgroup p Qp ⊓ U := hMap ▸ hgMap
    exact hFixed n hn ζ hζ (res g) hgBase
  · obtain ⟨ζ, hζ, g, hg, hmove⟩ := hMoved
    have hgMap : g ∈ PK.map res := hMap.symm ▸ hg
    obtain ⟨γ, hγ, hγg⟩ := hgMap
    refine ⟨ζ, hζ, γ, hγ, ?_⟩
    intro hfix
    apply hmove
    have hEval : γ ζ = g ζ := congrArg (fun σ : Gal(Ωp/Kp) => σ ζ) hγg
    exact hEval.symm.trans hfix
  · intro n hsn ζ hζ
    have hTransfer := map_autToPow_restrictScalars Kp K Ωp PK hζ
    change (PK.map res).map (hζ.autToPow Kp) = PK.map (hζ.autToPow K) at hTransfer
    rw [hMap] at hTransfer
    exact hTransfer.symm.trans (hImages n hsn ζ hζ)

end JannsenWingberg.CyclotomicMarking
