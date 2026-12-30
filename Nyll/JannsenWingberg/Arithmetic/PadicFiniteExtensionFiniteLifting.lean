/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionTwoStepLifting
public import Nyll.JannsenWingberg.Lifting.FiniteTwoLayerDescent
public import Nyll.JannsenWingberg.Arithmetic.PadicIntegerRingBase
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionClosure
public import Nyll.JannsenWingberg.Arithmetic.LocalNormalization
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.ArithmeticTame
public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildGroup
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-! # Actual finite lifts from the initial two wild layers -/

public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory LocalFieldTheory
open EtaleFundamentalGroups.Inertia SchemeTheory LowerQCentral CyclotomicMarking
open scoped ValuativeRel ContRepresentation

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- For every finite p-adic extension, one actual wild depth works for all
finite target groups: an epimorphism on the initial lower-Q quotient with
full wild image and a lift to the next quotient extends to the whole group.
The initial two layers remain explicit inputs to this continuation theorem. -/
theorem exists_padicFiniteExtensionClosure_finite_lift (hp2 : 2 < p)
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
      ∀ (H : Type) [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
        (W : Subgroup H) [W.Normal], IsPGroup p W →
        ∀ (r : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) 1),
          Function.Surjective r →
          Psep.map r.toMonoidHom = W.map (QuotientGroup.mk' (ambientTerm W (p ^ s) 1)) →
          (∃ r' : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) 2,
            (ambientTransition W (p ^ s) (by decide : 1 ≤ 2)).comp r' = r) →
          ∃ F : Gal(SeparableClosure K/K) →ₜ* H, Function.Surjective F ∧
            Psep.map F.toMonoidHom = W ∧
            (QuotientGroup.mk' (ambientTerm W (p ^ s) 1)).comp F.toMonoidHom = r.toMonoidHom := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK
    Qsep instMaxQsep Psep
  have hAll := exists_padicFiniteExtensionClosure_twoStep_lift p hp2 K Qp t
  obtain ⟨s, hs, hFixed, hMoved, hStep⟩ := hAll
  refine ⟨s, hs, hFixed, hMoved, ?_⟩
  intro H instGroupH instTopologyH instDiscreteH instFiniteH W instNormalW hW r hr hWild hLift
  exact exists_lift_of_twoStep W (p ^ s) hW (dvd_pow_self p hs.ne') Psep r hr hWild hLift
    (fun j hj g hg hw hl => hStep H W j hW hj g hg hw hl)


/-- The finite lifting theorem uses the original field, its original wild
subgroup and the supplied wild root depth. The common-closure depth is proved
equal to that depth from the fixed roots and the first moved root, so the
lower-Q series is unchanged. -/
theorem exists_actualPadicFiniteExtension_finite_lift (hp2 : 2 < p)
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal] :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Q
    ∀ (s : ℕ),
      (∀ n ≤ s, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ n) →
        ∀ u ∈ P, u ζ = ζ) →
      (∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        ∃ u ∈ P, u ζ ≠ ζ) →
      ∀ (H : Type) [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
        (W : Subgroup H) [W.Normal], IsPGroup p W →
        ∀ (r : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) 1),
          Function.Surjective r →
          P.map r.toMonoidHom = W.map (QuotientGroup.mk' (ambientTerm W (p ^ s) 1)) →
          (∃ r' : Gal(SeparableClosure K/K) →ₜ* H ⧸ ambientTerm W (p ^ s) 2,
            (ambientTransition W (p ^ s) (by decide : 1 ≤ 2)).comp r' = r) →
          ∃ F : Gal(SeparableClosure K/K) →ₜ* H, Function.Surjective F ∧
            P.map F.toMonoidHom = W ∧
            (QuotientGroup.mk' (ambientTerm W (p ^ s) 1)).comp F.toMonoidHom = r.toMonoidHom := by
  intro instLocal P s hFixed hMoved
  obtain ⟨j, hCommon⟩ := exists_padicFiniteExtensionClosure p K
  let : Algebra K Ωp := j.toRingHom.toAlgebra
  let : IsScalarTower Kp K Ωp :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  obtain ⟨_, t, _, _, _⟩ := hCommon
  let : IsLocalRing (normalizationCommAlgCat ℤ_[p] Ωp).carrier :=
    ArithmeticTame.padicNormalization_isLocalRing p
  let Qp : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier := IsLocalRing.maximalIdeal _
  let : Qp.IsMaximal := IsLocalRing.maximalIdeal.isMaximal _
  let : Algebra ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra p K
  let : Algebra.IsIntegral ℤ_[p] 𝒪[K] := padicIntegerRingAlgebra_isIntegral p K
  let : IsScalarTower ℤ_[p] 𝒪[K] Ωp := padicIntegerRingAlgebra_isScalarTower p K Ωp
  let : IsGalois K Ωp := IsGalois.tower_top_of_isGalois Kp K Ωp
  let QK : Ideal (normalizationCommAlgCat 𝒪[K] Ωp).carrier :=
    Qp.comap (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
  let : QK.IsMaximal := (inferInstance : Qp.IsMaximal).comap_bijective
    (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).toRingHom
    (normalizationIntegralBaseRingEquiv ℤ_[p] 𝒪[K] Ωp).bijective
  let Qsep : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
    QK.comap (t.restrictScalars 𝒪[K]).mapIntegralClosure.toRingHom
  let : Qsep.IsMaximal := (inferInstance : QK.IsMaximal).comap_bijective
    (t.restrictScalars 𝒪[K]).mapIntegralClosure.toRingHom
    (t.restrictScalars 𝒪[K]).mapIntegralClosure.bijective
  have hQ : Qsep = Q :=
    (IsLocalRing.eq_maximalIdeal (inferInstance : Qsep.IsMaximal)).trans
      (IsLocalRing.eq_maximalIdeal (inferInstance : Q.IsMaximal)).symm
  have hP : LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Qsep = P := by
    subst Q
    rfl
  obtain ⟨depth, _, hFixedRaw, hMovedRaw, hLift⟩ :=
    exists_padicFiniteExtensionClosure_finite_lift p hp2 K Qp t
  have hFixed' : ∀ n ≤ depth, ∀ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ n) →
      ∀ u ∈ P, u ζ = ζ := hP ▸ hFixedRaw
  have hMoved' : ∃ ζ : SeparableClosure K, IsPrimitiveRoot ζ (p ^ (depth + 1)) ∧
      ∃ u ∈ P, u ζ ≠ ζ := hP ▸ hMovedRaw
  have hDepth : depth = s := by
    apply Nat.le_antisymm
    · by_contra h
      obtain ⟨ζ, hζ, u, hu, hm⟩ := hMoved
      exact hm (hFixed' (s + 1) (Nat.succ_le_of_lt (Nat.lt_of_not_ge h)) ζ hζ u hu)
    · by_contra h
      obtain ⟨ζ, hζ, u, hu, hm⟩ := hMoved'
      exact hm (hFixed (depth + 1) (Nat.succ_le_of_lt (Nat.lt_of_not_ge h)) ζ hζ u hu)
  subst depth
  intro H instGroupH instTopologyH instDiscreteH instFiniteH W instNormalW hW r hr hWild hLift₂
  have hWildRaw :
      (LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Qsep).map r.toMonoidHom =
        W.map (QuotientGroup.mk' (ambientTerm W (p ^ s) 1)) := hP.symm ▸ hWild
  obtain ⟨F, hF, hFWild, hRed⟩ := hLift H W hW r hr hWildRaw hLift₂
  exact ⟨F, hF, hP ▸ hFWild, hRed⟩

end JannsenWingberg.Arithmetic
