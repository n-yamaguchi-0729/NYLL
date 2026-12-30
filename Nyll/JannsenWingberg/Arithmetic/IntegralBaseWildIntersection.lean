/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.NormalizationIntegralBaseInertia
public import Nyll.EtaleFundamentalGroups.Inertia.OriginalNormalizationInertiaAction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaCompact
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationWildProP
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.GaloisCohomology.Topology.GaloisRestrictionScalars
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimeToResidualCoreIntersection
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Original inertia after integral base enlargement in one ambient field -/

public section

noncomputable section

namespace JannsenWingberg

open EtaleFundamentalGroups.Inertia

universe uA uB u

attribute [local instance] normalizationInertiaImageAction

variable (A : Type uA) (B : Type uB) (F K Ω : Type u)
  [CommRing A] [CommRing B] [Field F] [Field K] [Field Ω]
  [Algebra A B] [Algebra A Ω] [Algebra B Ω]
  [IsScalarTower A B Ω] [Algebra.IsIntegral A B]
  [Algebra A F] [IsFractionRing A F]
  [Algebra B K] [IsFractionRing B K]
  [Algebra F K] [Algebra F Ω] [Algebra K Ω]
  [IsScalarTower F K Ω] [IsScalarTower A F Ω] [IsScalarTower B K Ω]
  [IsGalois F Ω] [IsGalois K Ω]

/-- The original inertia over the enlarged base embeds continuously into
the original inertia over the smaller base by scalar restriction. Its
range is the literal intersection with the scalar-restriction image,
using the same normalization prime in the same ambient field. -/
theorem exists_integralBaseInertiaRestriction
    (Q : Ideal (integralClosure A Ω)) :
    let QB := Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
    let _ : TopologicalSpace (actualNormalizationInertiaGroup B K Ω QB).carrier :=
      actualNormalizationInertiaGroup_topologicalSpace B K Ω QB
    let _ : TopologicalSpace (actualNormalizationInertiaGroup A F Ω Q).carrier :=
      actualNormalizationInertiaGroup_topologicalSpace A F Ω Q
    ∃ f : (actualNormalizationInertiaGroup B K Ω QB).carrier →ₜ*
        (actualNormalizationInertiaGroup A F Ω Q).carrier,
      Function.Injective f ∧
      (∀ σ, actualNormalizationInertiaElement A F Ω Q (f σ) =
        (actualNormalizationInertiaElement B K Ω QB σ).restrictScalars F) ∧
      f.toMonoidHom.range =
        ((AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range).comap
          (Q.inertia Gal(Ω/F)).subtype := by
  intro QB instTopB instTopA
  have hI := normalizationIntegralBase_inertia_comap (A := A) (B := B) F K Q
  have hmem (σ : (actualNormalizationInertiaGroup B K Ω QB).carrier) :
      σ.val.restrictScalars F ∈ Q.inertia Gal(Ω/F) := by
    have hs : σ.val ∈ (Q.inertia Gal(Ω/F)).comap (AlgEquiv.restrictScalarsHom F) := by
      rw [hI]
      exact σ.property
    exact hs
  let f : (actualNormalizationInertiaGroup B K Ω QB).carrier →ₜ*
      (actualNormalizationInertiaGroup A F Ω Q).carrier :=
    { toMonoidHom :=
        { toFun := fun σ => ⟨σ.val.restrictScalars F, hmem σ⟩
          map_one' := Subtype.ext rfl
          map_mul' := fun _ _ => Subtype.ext rfl }
      continuous_toFun :=
        ((InfiniteGalois.restrictScalarsHom_continuous F K Ω).comp
          continuous_subtypeVal).subtype_mk hmem }
  refine ⟨f, ?_, fun _ => rfl, ?_⟩
  · intro σ τ hστ
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    exact congrArg (fun a : (actualNormalizationInertiaGroup A F Ω Q).carrier =>
      (actualNormalizationInertiaElement A F Ω Q a) x) hστ
  · ext x
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ.val, rfl⟩
    · rintro ⟨σ, hσ⟩
      have hσI : σ ∈ QB.inertia Gal(Ω/K) := by
        rw [← hI]
        change σ.restrictScalars F ∈ Q.inertia Gal(Ω/F)
        have hσValue : σ.restrictScalars F = x.val := hσ
        exact hσValue.symm ▸ x.property
      exact ⟨⟨σ, hσI⟩, Subtype.ext hσ⟩

variable [IsDomain A] [IsDiscreteValuationRing A]
  [IsDomain B] [IsDiscreteValuationRing B]

/-- Scalar restriction sends the independently defined original wild
subgroup onto the intersection of the original wild image with the
scalar-restriction image. The prime is the same canonical comap in Ω;
normality of K/F is not required. -/
theorem integralBaseWildSubgroup_map_eq_inf
    (p : ℕ) [Fact p.Prime]
    [CharP (IsLocalRing.ResidueField A) p] [CharP (IsLocalRing.ResidueField B) p]
    (Q : Ideal (SchemeTheory.normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal] :
    let QB : Ideal (SchemeTheory.normalizationCommAlgCat B Ω).carrier :=
      Q.comap (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
    let _ : QB.IsMaximal := (inferInstance : Q.IsMaximal).comap_bijective
      (normalizationIntegralBaseRingEquiv A B Ω).toRingHom
      (normalizationIntegralBaseRingEquiv A B Ω).bijective
    (actualNormalizationWildSubgroup B K Ω QB).map
        ((AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).comp
          (actualNormalizationInertiaInclusion B K Ω QB).hom') =
      (actualNormalizationWildSubgroup A F Ω Q).map
          (actualNormalizationInertiaInclusion A F Ω Q).hom' ⊓
        (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range := by
  intro QB instMaxQB
  let : TopologicalSpace (actualNormalizationInertiaGroup B K Ω QB).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace B K Ω QB
  let : TopologicalSpace (actualNormalizationInertiaGroup A F Ω Q).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace A F Ω Q
  have : IsTopologicalGroup (actualNormalizationInertiaGroup A F Ω Q).carrier :=
    actualNormalizationInertiaGroup_isTopologicalGroup A F Ω Q
  have : T2Space (actualNormalizationInertiaGroup A F Ω Q).carrier :=
    actualNormalizationInertiaGroup_t2Space A F Ω Q
  have : CompactSpace (actualNormalizationInertiaGroup A F Ω Q).carrier :=
    actualNormalizationInertia_compactSpace A F Ω Q
  have : CompactSpace (actualNormalizationInertiaGroup B K Ω QB).carrier :=
    actualNormalizationInertia_compactSpace B K Ω QB
  obtain ⟨fRaw, _, hf, hRange⟩ := exists_integralBaseInertiaRestriction A B F K Ω Q
  let f : (actualNormalizationInertiaGroup B K Ω QB).carrier →ₜ*
      (actualNormalizationInertiaGroup A F Ω Q).carrier := fRaw
  let iF : (actualNormalizationInertiaGroup A F Ω Q).carrier →* Gal(Ω/F) :=
    (actualNormalizationInertiaInclusion A F Ω Q).hom'
  let iK : (actualNormalizationInertiaGroup B K Ω QB).carrier →* Gal(Ω/K) :=
    (actualNormalizationInertiaInclusion B K Ω QB).hom'
  let res : Gal(Ω/K) →* Gal(Ω/F) := AlgEquiv.restrictScalarsHom F
  change f.toMonoidHom.range = res.range.comap iF at hRange
  have hComp : iF.comp f.toMonoidHom = res.comp iK := by
    apply MonoidHom.ext
    intro σ
    exact hf σ
  have hClosed : IsClosed (f.toMonoidHom.range :
      Set (actualNormalizationInertiaGroup A F Ω Q).carrier) := by
    change IsClosed (Set.range f)
    exact (isCompact_range f.continuous_toFun).isClosed
  have hWildCore := actualNormalizationWildSubgroup_eq_primeToResidualCore A F Ω Q p
  have hCoreP : ProCGroups.ProC.HasOpenNormalBasisInClass
      (ProCGroups.FiniteGroupClass.pGroup p)
      (ProCGroups.ProC.proCResidualCore (ProCGroups.FiniteGroupClass.sigmaGroup ({p}ᶜ))
        (actualNormalizationInertiaGroup A F Ω Q).carrier) := by
    rw [← hWildCore]
    exact actualNormalizationWildGroup_hasPGroupOpenNormalBasis A F Ω Q p
  have hWild : (actualNormalizationWildSubgroup B K Ω QB).map f.toMonoidHom =
      actualNormalizationWildSubgroup A F Ω Q ⊓ f.toMonoidHom.range :=
    (actualNormalizationWildSubgroup_map_eq_rangeResidualCore B K Ω QB p f).trans
      ((primeToResidualCore_map_subtype_eq_inf p f.toMonoidHom.range hClosed hCoreP).trans
        (congrArg (fun S : Subgroup (actualNormalizationInertiaGroup A F Ω Q).carrier =>
          S ⊓ f.toMonoidHom.range) hWildCore.symm))
  have hAfter := congrArg
    (fun S : Subgroup (actualNormalizationInertiaGroup A F Ω Q).carrier => S.map iF) hWild
  have hiF : Function.Injective iF := Subtype.val_injective
  rw [Subgroup.map_map, hComp,
    Subgroup.map_inf (actualNormalizationWildSubgroup A F Ω Q) f.toMonoidHom.range iF hiF,
    hRange, Subgroup.map_comap_eq, ← inf_assoc,
    inf_eq_left.mpr ((actualNormalizationWildSubgroup A F Ω Q).map_le_range iF)] at hAfter
  exact hAfter

end JannsenWingberg
