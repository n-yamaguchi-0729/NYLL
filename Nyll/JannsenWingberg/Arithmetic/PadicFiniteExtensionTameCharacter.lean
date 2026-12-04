/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionOrientation
public import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionWildTopology
public import Nyll.JannsenWingberg.Arithmetic.FiniteCyclotomicTame
public import Nyll.JannsenWingberg.Arithmetic.LocalNormalization
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.LocalTameDegree
public import Nyll.JannsenWingberg.Tame.TameInertia
import Nyll.JannsenWingberg.Arithmetic.CyclotomicClosureTransport
import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionClosure
import Nyll.JannsenWingberg.Arithmetic.PadicFiniteExtensionClosureDepth
import Nyll.JannsenWingberg.Cohomology.OddCupTameFiniteImage
import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RingInertiaCharacterConjugation
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # One actual wild orientation and its finite character on the full tame quotient -/

public section

namespace JannsenWingberg.CyclotomicMarking

open EtaleFundamentalGroups.Inertia SchemeTheory
open scoped ValuativeRel

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The same actual depth and Q²-th root supply both the wild scalar
orientation and the continuous mod-Q character on the literal full tame
quotient. Its primitive Q-th root is the Q-th power of that same root. -/
theorem exists_padicFiniteExtensionWild_tameCharacter_orientation (hp2 : 2 < p)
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
        (∃ g, (θ g : ZMod ((p ^ s) ^ 2)) =
          1 - ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2))) ∧
        ∃ hRoot : IsPrimitiveRoot (ζ ^ (p ^ s)) (p ^ s),
          ∃ hNormal : PK.Normal,
            let _ : PK.Normal := hNormal
            ∃ χ : Gal(Ωp/K) ⧸ PK →ₜ* (ZMod (p ^ s))ˣ,
              ∀ g : Gal(Ωp/K),
                χ (QuotientGroup.mk' PK g) = hRoot.autToPow K g := by
  intro instIntegerAlgebra instIntegral instIntegerTower instGalois QK instMaxQK PK
  have hOrientation := exists_padicFiniteExtensionWild_scalarOrientation p hp2 K Qp
  obtain ⟨s, hs, hFixed, hMoved, ζ, hζ, hDiv, hValue⟩ := hOrientation
  have hRoot : IsPrimitiveRoot (ζ ^ (p ^ s)) (p ^ s) :=
    IsPrimitiveRoot.pow (pow_pos (pow_pos (Fact.out : p.Prime).pos s) 2)
      hζ (pow_two (p ^ s))
  have hNormal : PK.Normal :=
    (padicFiniteExtensionWildSubgroup_eq_comap_normal_closed p K Qp).2.1
  refine ⟨s, hs, hFixed, hMoved, ζ, hζ, hDiv, hValue, hRoot, hNormal, ?_⟩
  intro instNormal
  let : NeZero (p : Kp) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  let : ∀ i : ℕ, HasEnoughRootsOfUnity Ωp (p ^ i) := fun i => inferInstance
  exact exists_primePowerRootCharacter_quotient K Ωp p PK s hs hRoot
    (hFixed s le_rfl _ hRoot)

/-- The original finite p-adic field, its normalization prime and its literal
tame projection determine a positive wild root depth. One root at Q² supplies
both the actual wild orientation witness and the character on that same full
tame quotient. The common closure and its field comparison are constructed
internally and do not replace the original absolute Galois group. -/
theorem exists_actualPadicFiniteExtensionWild_tameCharacter_orientation (hp2 : 2 < p)
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal] :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let P := LocalTame.wildSubgroup 𝒪[K] K (SeparableClosure K) Q
    let π := LocalTame.projection 𝒪[K] K (SeparableClosure K) Q
    ∃ s : ℕ, 0 < s ∧
      (∀ n ≤ s, ∀ η : SeparableClosure K, IsPrimitiveRoot η (p ^ n) →
        ∀ g ∈ P, g η = η) ∧
      (∃ η : SeparableClosure K, IsPrimitiveRoot η (p ^ (s + 1)) ∧
        ∃ g ∈ P, g η ≠ η) ∧
      ∃ (ζ : SeparableClosure K) (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2)),
        let θ := (hζ.autToPow K).comp P.subtype
        (∀ g, ∃ k : ZMod ((p ^ s) ^ 2),
          (θ g : ZMod ((p ^ s) ^ 2)) - 1 = k * ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2))) ∧
        (∃ g, (θ g : ZMod ((p ^ s) ^ 2)) =
          1 - ((p ^ s : ℕ) : ZMod ((p ^ s) ^ 2))) ∧
        ∃ hRoot : IsPrimitiveRoot (ζ ^ (p ^ s)) (p ^ s),
          ∃ χ : LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q →ₜ* (ZMod (p ^ s))ˣ,
            ∀ g : Gal(SeparableClosure K/K), χ (π g) = hRoot.autToPow K g := by
  intro instLocal P π
  obtain ⟨j, hCommon⟩ := exists_padicFiniteExtensionClosure p K
  let : Algebra K Ωp := j.toRingHom.toAlgebra
  let : IsScalarTower Kp K Ωp :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  obtain ⟨_, t, _, _, _⟩ := hCommon
  let : IsLocalRing (normalizationCommAlgCat ℤ_[p] Ωp).carrier :=
    ArithmeticTame.padicNormalization_isLocalRing p
  let Qp : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier :=
    IsLocalRing.maximalIdeal _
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
  obtain ⟨s, hs, hFixedRaw, hMovedRaw, _⟩ :=
    exists_padicFiniteExtensionClosureWild_depth_images p hp2 K Qp t
  have hFixed : ∀ n ≤ s, ∀ η : SeparableClosure K, IsPrimitiveRoot η (p ^ n) →
      ∀ g ∈ P, g η = η := hP ▸ hFixedRaw
  have hMoved : ∃ η : SeparableClosure K, IsPrimitiveRoot η (p ^ (s + 1)) ∧
      ∃ g ∈ P, g η ≠ η := hP ▸ hMovedRaw
  have hp : p.Prime := Fact.out
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap Kp K).injective
  let : NeZero (p : K) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  let : ∀ i : ℕ, HasEnoughRootsOfUnity (SeparableClosure K) (p ^ i) := fun _ => inferInstance
  let : NeZero (((p ^ s) ^ 2 : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))⟩
  obtain ⟨ζ, hζ⟩ :=
    HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure K) ((p ^ s) ^ 2)
  have hRoot : IsPrimitiveRoot (ζ ^ (p ^ s)) (p ^ s) :=
    IsPrimitiveRoot.pow (pow_pos (pow_pos hp.pos s) 2) hζ (pow_two (p ^ s))
  have hOrientation := primePower_scalarOrientation_of_fixed_depth hp2 P s hs
    (hFixed s le_rfl) hMoved hζ
  refine ⟨s, hs, hFixed, hMoved, ζ, hζ, hOrientation.1, hOrientation.2, hRoot, ?_⟩
  exact exists_primePowerRootCharacter_quotient K (SeparableClosure K) p P s hs hRoot
    (hFixed s le_rfl _ hRoot)

section InertiaIndex

attribute [local instance] normalizationCommAlgGaloisAction

private theorem normalInertia_relIndex_dvd_index
    {G : Type*} [Group G] (H I : Subgroup G) [I.Normal] :
    H.relIndex I ∣ H.index := by
  have h := (MulAction.IsBlock.orbit_of_normal (G := G) (N := I)
    ((1 : G) : G ⧸ H)).ncard_dvd_card (MulAction.nonempty_orbit ((1 : G) : G ⧸ H))
  rw [← MulAction.index_stabilizer, ← MulAction.stabilizer_subgroupOf,
    MulAction.stabilizer_quotient] at h
  exact h

/-- The image of the same marked tame inertia under the actual root character
has index dividing the original p-adic degree. The finite extension need not
be Galois, and the common closure used in the proof changes none of the supplied
root, tame projection, marking or character. -/
theorem actualPadicFiniteExtension_tameCharacter_inertia_index_dvd
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal]
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p) :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    ∀ (q : ℕ)
      (eT : TamePresentation.Carrier q ≃ₜ*
        LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q)
      (_hDegree : (LocalTame.degree 𝒪[K] K (SeparableClosure K) Q).comp
        (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree q)
      (χ : LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q →ₜ* (ZMod p)ˣ),
      (∀ g : Gal(SeparableClosure K/K),
        χ (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q g) = hζ.autToPow K g) →
      (Subgroup.zpowers (χ (eT (TamePresentation.tau q)))).index ∣
        Module.finrank Kp K := by
  intro instLocal instResidue q eT hDegree χ hχ
  let Isep : Subgroup Gal(SeparableClosure K/K) := Q.inertia Gal(SeparableClosure K/K)
  obtain ⟨j, hCommon⟩ := exists_padicFiniteExtensionClosure p K
  let : Algebra K Ωp := j.toRingHom.toAlgebra
  let : IsScalarTower Kp K Ωp :=
    IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  obtain ⟨_, t, _, _, _⟩ := hCommon
  let : IsLocalRing (normalizationCommAlgCat ℤ_[p] Ωp).carrier :=
    ArithmeticTame.padicNormalization_isLocalRing p
  let Qp : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier :=
    IsLocalRing.maximalIdeal _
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
  let IK : Subgroup Gal(Ωp/K) := QK.inertia Gal(Ωp/K)
  let Ip : Subgroup Gal(Ωp/Kp) := Qp.inertia Gal(Ωp/Kp)
  let res : Gal(Ωp/K) →* Gal(Ωp/Kp) := AlgEquiv.restrictScalarsHom Kp
  let H := res.range
  have hIp : Ip.Normal :=
    RamificationTheory.HilbertRamification.DiscreteValuationRing.maximalIdeal_inertia_normal
      (normalizationCommAlgCat ℤ_[p] Ωp).carrier Gal(Ωp/Kp)
  have hIndex : H.index = Module.finrank Kp K :=
    (finiteExtension_restrictScalars_index Kp K Ωp).1
  have hRelative : (H.subgroupOf Ip).index ∣ Module.finrank Kp K := by
    rw [← hIndex]
    exact normalInertia_relIndex_dvd_index H Ip
  have hη : IsPrimitiveRoot (t ζ) p := hζ.map_of_injective t.injective
  let cI : Ip →* (ZMod p)ˣ := (hη.autToPow Kp).comp Ip.subtype
  have hSurjective : Function.Surjective cI := by
    intro u
    obtain ⟨i, hi⟩ := padicModCyclotomicCharacter_inertia_surjective Qp hη u
    refine ⟨i, ?_⟩
    change hη.autToPow Kp (ArithmeticTame.padicInertiaInclusion p Qp i) = u
    exact (padic_autToPow_eq_modCyclotomicCharacter hη _).trans hi
  have hImageIndex : ((H.subgroupOf Ip).map cI).index ∣ Module.finrank Kp K :=
    (Subgroup.index_map_dvd (H := H.subgroupOf Ip) (f := cI) hSurjective).trans hRelative
  have hIK : Ip.comap res = IK :=
    normalizationIntegralBase_inertia_comap (A := ℤ_[p]) (B := 𝒪[K]) Kp K Qp
  have hBase : IK.map res = H ⊓ Ip := by
    rw [← hIK]
    exact Subgroup.map_comap_eq res Ip
  let et := (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom
  have hTransport : Isep.map et = IK := by
    have h := normalizationInertia_closureTransport 𝒪[K] K (SeparableClosure K) Ωp t QK
    change (Qsep.inertia Gal(SeparableClosure K/K)).map et = IK at h
    rw [hQ] at h
    exact h
  have hImages : (H.subgroupOf Ip).map cI = Isep.map (hζ.autToPow K) := by
    calc
      (H.subgroupOf Ip).map cI =
          ((H.subgroupOf Ip).map Ip.subtype).map (hη.autToPow Kp) :=
        (Subgroup.map_map (H.subgroupOf Ip) (hη.autToPow Kp) Ip.subtype).symm
      _ = (H ⊓ Ip).map (hη.autToPow Kp) := by rw [Subgroup.subgroupOf_map_subtype]
      _ = (IK.map res).map (hη.autToPow Kp) := by rw [hBase]
      _ = IK.map (hη.autToPow K) := map_autToPow_restrictScalars Kp K Ωp IK hη
      _ = (Isep.map et).map (hη.autToPow K) := by rw [hTransport]
      _ = Isep.map (hζ.autToPow K) :=
        map_autToPow_closureTransport t Isep hζ hη rfl
  rw [hImages] at hImageIndex
  let π : Gal(SeparableClosure K/K) →ₜ* TamePresentation.Carrier q :=
    (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
      (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q)
  let κ : TamePresentation.Carrier q →ₜ* (ZMod p)ˣ :=
    χ.comp (ContinuousMonoidHom.toContinuousMonoidHom eT)
  have hπ : Function.Surjective π :=
    eT.symm.surjective.comp (LocalTame.projection_surjective 𝒪[K] K (SeparableClosure K) Q)
  have hDegreeπ : (TamePresentation.degree q).comp π =
      LocalTame.absoluteDegree 𝒪[K] K (SeparableClosure K) Q := by
    apply ContinuousMonoidHom.ext
    intro g
    have h := DFunLike.congr_fun hDegree (π g)
    change LocalTame.degree 𝒪[K] K (SeparableClosure K) Q
      (eT (eT.symm (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q g))) =
        TamePresentation.degree q (π g) at h
    rw [eT.apply_symm_apply] at h
    exact h.symm.trans (LocalTame.degree_projection 𝒪[K] K (SeparableClosure K) Q g)
  have hInertia : Isep = (TamePresentation.inertiaSubgroup q).comap π.toMonoidHom := by
    calc
      Isep = (LocalTame.absoluteDegree 𝒪[K] K (SeparableClosure K) Q).toMonoidHom.ker := by
        rw [LocalTame.absoluteDegree_ker]
        exact (Subgroup.range_subtype Isep).symm
      _ = ((TamePresentation.degree q).comp π).toMonoidHom.ker :=
        congrArg (fun f : Gal(SeparableClosure K/K) →ₜ* ClassFormation.ZHatMul =>
          f.toMonoidHom.ker) hDegreeπ.symm
      _ = ((TamePresentation.degree q).toMonoidHom.ker).comap π.toMonoidHom := rfl
      _ = (TamePresentation.inertiaSubgroup q).comap π.toMonoidHom := by
        rw [TamePresentation.degree_kernel_eq_inertiaSubgroup]
  have hInertiaImage : Isep.map π.toMonoidHom = TamePresentation.inertiaSubgroup q := by
    rw [hInertia]
    exact Subgroup.map_comap_eq_self_of_surjective hπ _
  have hCharacter : κ.toMonoidHom.comp π.toMonoidHom = hζ.autToPow K := by
    apply MonoidHom.ext
    intro g
    change χ (eT (eT.symm (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q g))) = _
    rw [eT.apply_symm_apply]
    exact hχ g
  have hGenerator : Isep.map (hζ.autToPow K) = Subgroup.zpowers (κ (TamePresentation.tau q)) := by
    rw [← hCharacter, ← Subgroup.map_map, hInertiaImage]
    exact TamePresentation.map_inertiaSubgroup_eq_zpowers q κ
  rw [hGenerator] at hImageIndex
  exact hImageIndex

/-- The original root character determines the parity alternatives on the same tame inertia.
A square inertia value forces even p-adic degree. At odd degree its value is nonsquare,
and its halfway power is minus one both before and after taking the same dyadic part. -/
theorem actualPadicFiniteExtension_tameCharacter_inertia_parity (hp2 : p ≠ 2)
    (K : Type) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation K)]
    (Q : Ideal (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier) [Q.IsMaximal]
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ p) :
    let _ : IsLocalRing (normalizationCommAlgCat 𝒪[K] (SeparableClosure K)).carrier :=
      localNormalization_isLocalRing K (SeparableClosure K)
    let _ : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
    ∀ (q : ℕ)
      (eT : TamePresentation.Carrier q ≃ₜ*
        LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q)
      (_hDegree : (LocalTame.degree 𝒪[K] K (SeparableClosure K) Q).comp
        (ContinuousMonoidHom.toContinuousMonoidHom eT) = TamePresentation.degree q)
      (χ : LocalTame.TameQuotient 𝒪[K] K (SeparableClosure K) Q →ₜ* (ZMod p)ˣ),
      (∀ g : Gal(SeparableClosure K/K),
        χ (LocalTame.projection 𝒪[K] K (SeparableClosure K) Q g) = hζ.autToPow K g) →
      (IsSquare (χ (eT (TamePresentation.tau q)) : ZMod p) →
        Even (Module.finrank Kp K)) ∧
      (Odd (Module.finrank Kp K) →
        ¬ IsSquare (χ (eT (TamePresentation.tau q)) : ZMod p) ∧
        χ (eT (TamePresentation.tau q)) ^ ((p - 1) / 2) = -1 ∧
        χ (eT (profinitePower (TamePresentation.tau q)
          (primeIdempotent ⟨2, Nat.prime_two⟩))) ^ ((p - 1) / 2) = -1) := by
  intro instLocal instResidue q eT hDegree χ hχ
  let u : (ZMod p)ˣ := χ (eT (TamePresentation.tau q))
  have hIndex := actualPadicFiniteExtension_tameCharacter_inertia_index_dvd
    p K Q hζ q eT hDegree χ hχ
  change (Subgroup.zpowers u).index ∣ Module.finrank Kp K at hIndex
  have hp : p.Prime := Fact.out
  have hSquareIndex : (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = 2 := by
    rw [IsCyclic.index_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units,
      Nat.gcd_eq_right (hp.even_sub_one hp2).two_dvd]
  have hEvenOfSquare (hu : IsSquare (u : ZMod p)) : Even (Module.finrank Kp K) := by
    obtain ⟨v, hv⟩ := Units.isSquare_coe_iff.mp hu
    have hle : Subgroup.zpowers u ≤ (powMonoidHom 2 : (ZMod p)ˣ →* (ZMod p)ˣ).range :=
      Subgroup.zpowers_le.mpr ⟨v, by
        simpa only [powMonoidHom_apply, pow_two] using hv.symm⟩
    apply even_iff_two_dvd.mpr
    rw [← hSquareIndex]
    exact (Subgroup.index_dvd_of_le hle).trans hIndex
  refine ⟨hEvenOfSquare, ?_⟩
  intro hOdd
  have hNonSquare : ¬ IsSquare (u : ZMod p) :=
    fun hu => (Nat.not_even_iff_odd.mpr hOdd) (hEvenOfSquare hu)
  have hChar : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  have hHalf : p / 2 = (p - 1) / 2 := by
    have hOddP := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  have hPower : u ^ ((p - 1) / 2) = -1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hDichotomy := FiniteField.pow_dichotomy hChar (Units.ne_zero u)
    rw [ZMod.card, hHalf] at hDichotomy
    exact hDichotomy.resolve_left (fun hOne => hNonSquare
      ((FiniteField.isSquare_iff hChar (Units.ne_zero u)).mpr
        (by simpa only [ZMod.card, hHalf] using hOne)))
  have hDyadic :
      profinitePower u (primeIdempotent ⟨2, Nat.prime_two⟩) ^ ((p - 1) / 2) = -1 :=
    dyadicCharacter_pow_eq_neg_one (MonoidHom.id (ZMod p)ˣ) u ((p - 1) / 2) hPower
  let κ : TamePresentation.Carrier q →ₜ* (ZMod p)ˣ :=
    χ.comp (ContinuousMonoidHom.toContinuousMonoidHom eT)
  refine ⟨hNonSquare, hPower, ?_⟩
  change κ (profinitePower (TamePresentation.tau q)
    (primeIdempotent ⟨2, Nat.prime_two⟩)) ^ ((p - 1) / 2) = -1
  rw [map_profinitePower]
  exact hDyadic

end InertiaIndex

end JannsenWingberg.CyclotomicMarking
