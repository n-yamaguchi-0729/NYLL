/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionCyclotomicDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicOrientationFromDepth
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A witnessed prime-power orientation of the original finite-extension wild group -/

public section

namespace JannsenWingberg.CyclotomicMarking

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The original finite-extension wild subgroup has an actual root at Q²
and an actual scalar orientation, with Q=p^s from its positive fixed-root depth.
The original valuation, closure, prime and wild subgroup are retained. -/
theorem exists_padicFiniteExtensionWild_scalarOrientation (hp2 : 2 < p)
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
      ∃ (ζ : Ωp) (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)),
        let θ := (hζ.autToPow K).comp PK.subtype
        (∀ g, ∃ k : ZMod ((p ^ s) ^ 2),
          (θ g : ZMod ((p ^ s) ^ 2)) - 1 = k * ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2))) ∧
        ∃ g, (θ g : ZMod ((p ^ s) ^ 2)) = 1 - ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2)) := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK PK
  have hDepth := exists_padicFiniteExtensionWild_depth_images p hp2 K Qp
  obtain ⟨s, hs, hFixed, hMoved, _⟩ := hDepth
  let : NeZero (((p ^ s) ^ 2 : ℕ) : Kp) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ωp ((p ^ s) ^ 2)
  exact ⟨s, hs, hFixed, hMoved, ζ, hζ,
    primePower_scalarOrientation_of_fixed_depth hp2 PK s hs (hFixed s le_rfl) hMoved hζ⟩

end JannsenWingberg.CyclotomicMarking
