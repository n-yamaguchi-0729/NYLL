/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.GaloisIntegerRing
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.IdealQuotients
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ResidueGalois

/-! # Residue coordinates for a fixed uniformizer -/

public section

namespace LocalFieldTheory

open scoped ValuativeRel

variable (K L : Type*) [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]

/-- Multiplication by a uniformizer power identifies the residue action with the Galois action
on a successive maximal-ideal quotient for each automorphism fixing that uniformizer. -/
theorem residueAddEquivMaximalIdealPowSuccQuot_galois_of_fixed_uniformizer
    (ϖ : 𝒪[L]) (hϖ : Irreducible ϖ) (n : ℕ) (σ : Gal(L/K))
    (hσ : galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ ϖ = ϖ) (x : 𝓀[L]) :
    galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure K L n σ
        (residueAddEquivMaximalIdealPowSuccQuotOfIrreducible L ϖ hϖ n x) =
      residueAddEquivMaximalIdealPowSuccQuotOfIrreducible L ϖ hϖ n
        (galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ x) := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective x
  rw [galoisGroupResidueFieldEquivOfIsIntegralClosure_residue]
  simp only [residueAddEquivMaximalIdealPowSuccQuotOfIrreducible_residue,
    maximalIdealPowSuccQuotMulUniformizerPowMap_apply,
    galoisGroupMaximalIdealPowSuccQuotMapEquivOfIsIntegralClosure_mk]
  congr 1
  apply Subtype.ext
  change galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
      ((maximalIdealPowMulUniformizerPowMap L ϖ hϖ n r : (𝓂[L] ^ n : Ideal 𝒪[L])) :
        𝒪[L]) =
    ((maximalIdealPowMulUniformizerPowMap L ϖ hϖ n
      (galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ r) :
        (𝓂[L] ^ n : Ideal 𝒪[L])) : 𝒪[L])
  rw [maximalIdealPowMulUniformizerPowMap_apply, maximalIdealPowMulUniformizerPowMap_apply,
    map_mul, map_pow, hσ]

/-- The residue coordinates on consecutive principal-unit quotients intertwine each Galois
automorphism fixing the chosen uniformizer. -/
theorem principalUnitsSuccQuotResidue_galois_of_fixed_uniformizer
    (ϖ : 𝒪[L]) (hϖ : Irreducible ϖ) (n : ℕ) (hn : 1 ≤ n) (σ : Gal(L/K))
    (hσ : galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ ϖ = ϖ) (x : 𝓀[L]) :
    letI := galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure K L n
    σ • (principalUnitsSuccQuotAddEquivResidueOfIrreducible L ϖ hϖ n hn).symm x =
      (principalUnitsSuccQuotAddEquivResidueOfIrreducible L ϖ hϖ n hn).symm
        (galoisGroupResidueFieldEquivOfIsIntegralClosure K L σ x) := by
  rw [galoisGroupPrincipalUnitsSuccQuotAddDistribMulActionOfIsIntegralClosure_smul,
    principalUnitsSuccQuotAddEquivResidueOfIrreducible_symm_apply,
    principalUnitsSuccQuotAddEquivResidueOfIrreducible_symm_apply]
  change Additive.ofMul (galoisGroupPrincipalUnitsSuccQuotMapEquivOfIsIntegralClosure K L n σ
      (principalUnitsSuccQuotOfMaximalIdealPowSuccQuot L n hn
        (residueAddEquivMaximalIdealPowSuccQuotOfIrreducible L ϖ hϖ n x))) = _
  rw [principalUnitsSuccQuotOfMaximalIdealPowSuccQuotAdd_galoisGroup_of_isIntegralClosure,
    residueAddEquivMaximalIdealPowSuccQuot_galois_of_fixed_uniformizer K L ϖ hϖ n σ hσ]

end LocalFieldTheory
