/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Kummer.Concrete.GaloisClosureTransport
public import Nyll.SchemeTheory.RingTheory.Ramification.FiniteLevelInertiaImage
public import Nyll.EtaleFundamentalGroups.Inertia.ActualWildResidualCore
public import Nyll.EtaleFundamentalGroups.Inertia.ActualNormalizationInertiaTopology
public import Nyll.EtaleFundamentalGroups.Inertia.ActualFiniteInertiaRestriction
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Original normalization actions under a common-closure equivalence -/

public section

namespace JannsenWingberg

open EtaleFundamentalGroups.Inertia

universe uA uK uΩ uΩ'

attribute [local instance] normalizationInertiaImageAction

variable (A : Type uA) (K : Type uK) (Ω : Type uΩ) (Ω' : Type uΩ')
  [CommRing A] [Field K] [Field Ω] [Field Ω']
  [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra K Ω'] [Algebra A Ω] [Algebra A Ω']
  [IsScalarTower A K Ω] [IsScalarTower A K Ω']
  [IsGalois K Ω] [IsGalois K Ω']

/-- The same field equivalence intertwines the original actions on the two
literal integral closures. The automorphism on the target is the actual
Krull-continuous conjugation through that field equivalence. -/
theorem normalizationAction_closureTransport
    (t : Ω ≃ₐ[K] Ω') (σ : Gal(Ω/K)) (b : integralClosure A Ω) :
    (t.restrictScalars A).mapIntegralClosure (σ • b) =
      KummerTheory.galoisClosureTransport t σ •
        (t.restrictScalars A).mapIntegralClosure b := by
  have hσ : σ (b : Ω) = ((σ • b : integralClosure A Ω) : Ω) :=
    DFunLike.congr_fun (normalizationInertiaImageAction_comp_inclusion A K Ω σ) b
  have hσ' :
      KummerTheory.galoisClosureTransport t σ
          ((t.restrictScalars A).mapIntegralClosure b : Ω') =
        ((KummerTheory.galoisClosureTransport t σ •
          (t.restrictScalars A).mapIntegralClosure b : integralClosure A Ω') : Ω') :=
    DFunLike.congr_fun (normalizationInertiaImageAction_comp_inclusion A K Ω'
      (KummerTheory.galoisClosureTransport t σ))
      ((t.restrictScalars A).mapIntegralClosure b)
  apply Subtype.ext
  change t ((σ • b : integralClosure A Ω) : Ω) = _
  rw [← hσ, ← hσ']
  change t (σ (b : Ω)) = KummerTheory.galoisClosureTransport t σ (t (b : Ω))
  rw [KummerTheory.galoisClosureTransport_apply, t.symm_apply_apply]

/-- The same closure transport maps the actual inertia of the literal
pulled-back prime onto the actual inertia of the target prime. -/
theorem normalizationInertia_closureTransport
    (t : Ω ≃ₐ[K] Ω') (Q' : Ideal (integralClosure A Ω')) :
    ((Q'.comap (t.restrictScalars A).mapIntegralClosure.toRingHom).inertia Gal(Ω/K)).map
        (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom =
      Q'.inertia Gal(Ω'/K) := by
  let e : integralClosure A Ω ≃ₐ[A] integralClosure A Ω' :=
    (t.restrictScalars A).mapIntegralClosure
  have hAction (σ : Gal(Ω/K)) (b : integralClosure A Ω) :
      e (σ • b) = KummerTheory.galoisClosureTransport t σ • e b :=
    normalizationAction_closureTransport A K Ω Ω' t σ b
  apply le_antisymm
  · rintro _ ⟨σ, hσ, rfl⟩ b'
    obtain ⟨b, rfl⟩ := e.surjective b'
    have hb := hσ b
    change e (σ • b - b) ∈ Q' at hb
    rw [map_sub, hAction] at hb
    exact hb
  · intro τ hτ
    refine ⟨(KummerTheory.galoisClosureTransport t).symm τ, ?_,
      (KummerTheory.galoisClosureTransport t).apply_symm_apply τ⟩
    intro b
    change e ((KummerTheory.galoisClosureTransport t).symm τ • b - b) ∈ Q'
    rw [map_sub, hAction, ContinuousMulEquiv.apply_symm_apply]
    exact hτ (e b)

/-- The same closure equivalence maps the independently defined original
wild image onto the original target wild image. The source prime is the
literal comap; wild preservation follows from the proved inertia image
identity and the intrinsic residual-core characterization. -/
theorem normalizationWild_closureTransport
    [IsDomain A] [IsDiscreteValuationRing A]
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    (Ω₂ : Type uΩ) [Field Ω₂] [Algebra K Ω₂] [Algebra A Ω₂]
    [IsScalarTower A K Ω₂] [IsGalois K Ω₂]
    (t : Ω ≃ₐ[K] Ω₂)
    (Q₂ : Ideal (SchemeTheory.normalizationCommAlgCat A Ω₂).carrier) [Q₂.IsMaximal] :
    let Q : Ideal (SchemeTheory.normalizationCommAlgCat A Ω).carrier :=
      Q₂.comap (t.restrictScalars A).mapIntegralClosure.toRingHom
    let _ : Q.IsMaximal := (inferInstance : Q₂.IsMaximal).comap_bijective
      (t.restrictScalars A).mapIntegralClosure.toRingHom
      (t.restrictScalars A).mapIntegralClosure.bijective
    ((actualNormalizationWildSubgroup A K Ω Q).map
        (actualNormalizationInertiaInclusion A K Ω Q).hom').map
        (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom =
      (actualNormalizationWildSubgroup A K Ω₂ Q₂).map
        (actualNormalizationInertiaInclusion A K Ω₂ Q₂).hom' := by
  intro Q instMaxQ
  let : TopologicalSpace (actualNormalizationInertiaGroup A K Ω Q).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace A K Ω Q
  let : TopologicalSpace (actualNormalizationInertiaGroup A K Ω₂ Q₂).carrier :=
    actualNormalizationInertiaGroup_topologicalSpace A K Ω₂ Q₂
  let f : (actualNormalizationInertiaGroup A K Ω Q).carrier →ₜ* Gal(Ω/K) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A K Ω Q).hom'
      continuous_toFun := by
        change Continuous (actualNormalizationInertiaElement A K Ω Q)
        exact continuous_induced_dom }
  let g : (actualNormalizationInertiaGroup A K Ω₂ Q₂).carrier →ₜ* Gal(Ω₂/K) :=
    { toMonoidHom := (actualNormalizationInertiaInclusion A K Ω₂ Q₂).hom'
      continuous_toFun := by
        change Continuous (actualNormalizationInertiaElement A K Ω₂ Q₂)
        exact continuous_induced_dom }
  let e : Gal(Ω/K) →ₜ* Gal(Ω₂/K) :=
    { toMonoidHom := (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom
      continuous_toFun := (KummerTheory.galoisClosureTransport t).continuous_toFun }
  have hRange : f.toMonoidHom.range.map e.toMonoidHom = g.toMonoidHom.range := by
    let : MulSemiringAction Gal(Ω/K) (SchemeTheory.normalizationCommAlgCat A Ω).carrier :=
      normalizationCommAlgGaloisAction A K Ω
    let : MulSemiringAction Gal(Ω₂/K) (SchemeTheory.normalizationCommAlgCat A Ω₂).carrier :=
      normalizationCommAlgGaloisAction A K Ω₂
    change (Q.inertia Gal(Ω/K)).subtype.range.map
        (KummerTheory.galoisClosureTransport t).toMulEquiv.toMonoidHom =
      (Q₂.inertia Gal(Ω₂/K)).subtype.range
    rw [Subgroup.range_subtype, Subgroup.range_subtype]
    exact normalizationInertia_closureTransport A K Ω Ω₂ t Q₂
  exact actualNormalizationWildSubgroup_map_map_eq_of_inertiaRange_map
    A K Ω Q p A K Ω₂ Q₂ f g e hRange

end JannsenWingberg
