/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionClosureDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicOrientationFromDepth
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates
public import Nyll.JannsenWingberg.Lifting.InvariantLayerDual
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Ring.Parity

/-! # Actual prime-power two-layer duality for every finite p-adic extension -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory TopRep ClassFieldTheory.Brauer
open EtaleFundamentalGroups.Inertia SchemeTheory LowerQCentral CyclotomicMarking
open scoped ValuativeRel ContRepresentation

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- One actual wild root depth and an actual Q²-th root in the original
separable closure give surjectivity of invariant Kummer duals for every
compatible pair of lower-Q central layers. No orientation hypothesis is
assumed: it is constructed from the original finite extension. -/
theorem exists_padicFiniteExtensionClosure_twoLayerDual (hp2 : 2 < p)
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
      ∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ ((p ^ s) ^ 2) ∧
        ∀ (W : Type) [Group W] {j : ℕ}, 1 ≤ j →
          ∀ (ψ : Psep →* W ⧸ term (G := W) (p ^ s) 1), Function.Surjective ψ →
          ∀ (A B : TopRep ℤ Gal(SeparableClosure K/K)) (q : B ⟶ A)
            (eA : Additive (Layer (G := W) (p ^ s) j) ≃+ A)
            (eB : Additive (TwoLayers (G := W) (p ^ s) j) ≃+ B),
            (∀ x : term (G := W) (p ^ s) j,
              q (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
                eA (Additive.ofMul (QuotientGroup.mk' _ x))) →
            (∀ (g : Psep) c, ψ g = QuotientGroup.mk' (term (p ^ s) 1) c →
              ∀ x : term (G := W) (p ^ s) j,
                B.ρ g.val (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
                  eB (Additive.ofMul (QuotientGroup.mk' _ (MulAut.conjNormal c x)))) →
            Function.Surjective ((TopRep.invariantsFunctor ℤ Gal(SeparableClosure K/K)).map
              (discreteLinearDualPullback (separableMuTopRep K ((p ^ s) ^ 2)) q)).hom := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK
    Qsep instMaxQsep Psep
  have hDepth := exists_padicFiniteExtensionClosureWild_depth_images p hp2 K Qp t
  obtain ⟨s, hs, hFixed, hMoved, _⟩ := hDepth
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap Kp K).injective
  let : NeZero (((p ^ s) ^ 2 : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) ((p ^ s) ^ 2)
  have hOrientation := primePower_scalarOrientation_of_fixed_depth hp2 Psep s hs
    (hFixed s le_rfl) hMoved hζ
  have hOdd : Odd (p ^ s) := ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp2)).pow
  refine ⟨s, hs, hFixed, hMoved, ζ, hζ, ?_⟩
  intro W instGroupW j hj ψ hψ A B q eA eB hq hB
  let θ := (hζ.autToPow K).comp Psep.subtype
  let e := separableMuCoordinates K ((p ^ s) ^ 2) hζ
  exact surjective_layerDualPullback_invariants hOdd hj Psep.subtype ψ hψ θ
    hOrientation.1 hOrientation.2 (separableMuTopRep K ((p ^ s) ^ 2)) q e
    (fun g x => separableMuCoordinates_equivariant K ((p ^ s) ^ 2) hζ g.val _
      (hζ.autToPow_spec K g.val).symm x) eA eB hq hB

end JannsenWingberg.Arithmetic
