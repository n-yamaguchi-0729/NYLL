/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase
public import Nyll.SchemeTheory.FiniteEtale.ClopenFull
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DVRCompletionSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCompleteGeometricSpecialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FamilySpecializationValuation
public import Nyll.EtaleFundamentalGroups.StrictHenselian.SpecializationSpecifiedLift
public import Nyll.EtaleFundamentalGroups.GeometricFiber.NoetherianSpecializationExistence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.NeighborhoodsStalksPoints.StalksTestMaps

/-!
# Specialization existence over an arbitrary base scheme

The chosen valuation family has a strictly henselian local base. The
proper henselian comparison gives specialization over that ring. The
cartesian comparisons then transport the path and the triangle to the
original total space.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.PreGaloisCategory IsLocalRing AlgebraicGeometry.FiniteEtale

namespace EtaleFundamentalGroups.StrictHenselian

universe u

attribute [local instance] FiniteEtale.finiteEtaleOverCategory
  FiniteEtale.finiteEtaleHasPullbacksAlong
  FiniteEtale.finiteEtaleIsStableUnderBaseChangeAlong

/-- Two specified connected geometric fibers suffice for specialization
over an arbitrary strict henselian local base. The map, geometric points,
path, and triangle to the original total space are constructed. -/
theorem exists_henselianSpecialization_of_connectedFibers
    (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (ResidueField A)]
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (p : Spec (CommRingCat.of A) ⟶ S)
    {K k : Type u} [Field K] [Field k] [IsSepClosed k]
    (ψ : A →+* K) (o : ResidueField A →+* k)
    (hgeneric : ConnectedSpace ↥(pullback
      (Spec.map (CommRingCat.ofHom ψ)) (pullback.fst p f)))
    (hspecial : ConnectedSpace ↥(pullback
      (Spec.map (CommRingCat.ofHom (o.comp (residue A)))) (pullback.fst p f))) :
    let g := pullback.fst p f
    let γ := Spec.map (CommRingCat.ofHom ψ)
    let δ := Spec.map (CommRingCat.ofHom (o.comp (residue A)))
    ∃ (Ωη : Type u) (_ : Field Ωη) (_ : IsAlgClosed Ωη)
      (Ωs : Type u) (_ : Field Ωs) (_ : IsAlgClosed Ωs)
      (xη : Spec (.of Ωη) ⟶ pullback γ g) (xs : Spec (.of Ωs) ⟶ pullback δ g)
      (τ : FiniteEtale.fiber (xη ≫ (pullback.snd γ g ≫ pullback.snd p f)) ≅
        FiniteEtale.fiber (xs ≫ (pullback.snd δ g ≫ pullback.snd p f)))
      (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs)),
      ∀ a, fundamentalGroupHom (pullback.snd δ g ≫ pullback.snd p f) xs (sp a) =
        continuousConjAut τ
          (fundamentalGroupHom (pullback.snd γ g ≫ pullback.snd p f) xη a) := by
  intro g γ δ
  let qη := pullbackSymmetry g γ
  let qs := pullbackSymmetry g δ
  let : (FiniteEtale.pullback qη.hom).IsEquivalence :=
    by
      have : (finiteEtaleBaseChange qη.hom).IsEquivalence :=
        isEquivalence_finiteEtaleBaseChange_of_isIso qη.hom
      unfold FiniteEtale.pullback
      infer_instance
  let : (FiniteEtale.pullback qs.hom).IsEquivalence :=
    by
      have : (finiteEtaleBaseChange qs.hom).IsEquivalence :=
        isEquivalence_finiteEtaleBaseChange_of_isIso qs.hom
      unfold FiniteEtale.pullback
      infer_instance
  let : ConnectedSpace ↥(pullback g γ) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full qη.hom).mpr hgeneric
  let : ConnectedSpace ↥(pullback g δ) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full qs.hom).mpr hspecial
  have hδ : δ = Spec.map (CommRingCat.ofHom o) ≫
      Spec.map (CommRingCat.ofHom (residue A)) :=
    Spec.map_comp (CommRingCat.ofHom (residue A)) (CommRingCat.ofHom o)
  let : (FiniteEtale.pullback (pullback.fst g δ)).IsEquivalence :=
    pullback_geometricClosedFiber_isEquivalence_of_henselianRing A g δ o hδ
      (.of_hasPullback g δ)
  let : ConnectedSpace ↥(pullback p f) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full (pullback.fst g δ)).mp
      inferInstance
  let yη := Classical.choice (inferInstance : Nonempty ↥(pullback g γ))
  let ys := Classical.choice (inferInstance : Nonempty ↥(pullback g δ))
  let xη := (pullback g γ).algClosedPointHom yη
  let xs := (pullback g δ).algClosedPointHom ys
  obtain ⟨τ⟩ := nonempty_fiber_iso (xη ≫ pullback.fst g γ) (xs ≫ pullback.fst g δ)
  obtain ⟨τ', sp, hsp⟩ := transportSpecializationThroughFiberComparisons
    qη.hom qs.hom (pullback.fst g γ) (pullback.fst g δ)
    (pullback.snd γ g ≫ pullback.snd p f) (pullback.snd δ g ≫ pullback.snd p f)
    (pullback.snd p f) (by dsimp only [qη]; rw [pullbackSymmetry_hom_comp_snd_assoc])
    (by dsimp only [qs]; rw [pullbackSymmetry_hom_comp_snd_assoc]) xη xs τ
    (properCompleteGeometricSpecializationHom A g δ o hδ γ xη xs τ)
    (properCompleteGeometricSpecializationHom_triangle A g δ o hδ γ xη xs τ)
  exact ⟨AlgebraicClosure ((pullback g γ).residueField yη), inferInstance, inferInstance,
    AlgebraicClosure ((pullback g δ).residueField ys), inferInstance, inferInstance,
    xη ≫ qη.hom, xs ≫ qs.hom, τ', sp, hsp⟩

/-- A chosen geometric specialization over an arbitrary base gives a
continuous map on the two connected geometric fibers, with constructed
geometric points, path, and the original total-space triangle. -/
theorem exists_familySpecialization_of_connectedFibers
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {ks kt : Type u} [Field ks] [IsSepClosed ks] [Field kt] [IsAlgClosed kt]
    (s : Spec (.of ks) ⟶ S) (t : Spec (.of kt) ⟶ S)
    (h : t (closedPoint kt) ⤳ s (closedPoint ks))
    (ψ : geometricStalk
      (Spec.map (CommRingCat.ofHom (Scheme.stalkClosedPointTo s).hom)) →+* kt)
    (hψ : ψ.comp (geometricStalkStructureMap (Scheme.stalkClosedPointTo s).hom) =
      (Scheme.stalkSpecializationToField (s (closedPoint ks)) t h).hom)
    (hgeneric : ConnectedSpace ↥(pullback t f))
    (hspecial : ConnectedSpace ↥(pullback s f)) :
    ∃ (Ωη : Type u) (_ : Field Ωη) (_ : IsAlgClosed Ωη)
      (Ωs : Type u) (_ : Field Ωs) (_ : IsAlgClosed Ωs)
      (xη : Spec (.of Ωη) ⟶ pullback t f) (xs : Spec (.of Ωs) ⟶ pullback s f)
      (τ : FiniteEtale.fiber (xη ≫ pullback.snd t f) ≅
        FiniteEtale.fiber (xs ≫ pullback.snd s f))
      (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs)),
      ∀ a, fundamentalGroupHom (pullback.snd s f) xs (sp a) =
        continuousConjAut τ (fundamentalGroupHom (pullback.snd t f) xη a) := by
  obtain ⟨V, hV, hVr, k, hk, hkc, j, o, α, _, _, _, hdata⟩ :=
    exists_valuationFamily_of_specializationLift f s t h ψ hψ
  let p := Spec.map (CommRingCat.ofHom α) ≫ localGeometricStalkToScheme s
  let g := pullback.fst p f
  let γ := Spec.map (CommRingCat.ofHom (algebraMap V kt))
  let δ := Spec.map (CommRingCat.ofHom (o.comp (residue V)))
  obtain ⟨qη, qs, _, _, hηtri, hηiso, _, hstri, _, _, hseq, _⟩ := hdata
  have : IsIso qη := hηiso
  have : (FiniteEtale.pullback qη).IsEquivalence :=
    by
      have : (finiteEtaleBaseChange qη).IsEquivalence :=
        isEquivalence_finiteEtaleBaseChange_of_isIso qη
      unfold FiniteEtale.pullback
      infer_instance
  have : (FiniteEtale.pullback qs).IsEquivalence := hseq
  have hgenericV : ConnectedSpace ↥(pullback γ g) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full qη).mpr hgeneric
  have hspecialV : ConnectedSpace ↥(pullback δ g) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full qs).mpr hspecial
  obtain ⟨Ωη, hΩη, hΩηc, Ωs, hΩs, hΩsc, xη, xs, τ, sp, hsp⟩ :=
    exists_henselianSpecialization_of_connectedFibers
      V f p (algebraMap V kt) o hgenericV hspecialV
  let jη := pullback.snd γ g ≫ pullback.snd p f
  let js := pullback.snd δ g ≫ pullback.snd p f
  have hη' : qη ≫ pullback.snd t f = jη ≫ 𝟙 X :=
    hηtri.trans (Category.comp_id jη).symm
  have hs' : qs ≫ pullback.snd s f = js ≫ 𝟙 X :=
    hstri.trans (Category.comp_id js).symm
  obtain ⟨τ', sp', hsp'⟩ := transportSpecializationThroughFiberComparisons
    qη qs jη js (pullback.snd t f) (pullback.snd s f) (𝟙 X)
      hη' hs' xη xs τ sp hsp
  exact ⟨Ωη, hΩη, hΩηc, Ωs, hΩs, hΩsc, xη ≫ qη, xs ≫ qs, τ', sp', hsp'⟩

/-- A specialization with algebraically closed generic pointing field
supplies its own geometric lift. The base is arbitrary, and the actual
map, path and original total-space triangle are constructed. -/
theorem exists_familySpecialization_of_specializes_of_connectedFibers
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {ks kt : Type u} [Field ks] [IsSepClosed ks] [Field kt] [IsAlgClosed kt]
    (s : Spec (.of ks) ⟶ S) (t : Spec (.of kt) ⟶ S)
    (h : t (closedPoint kt) ⤳ s (closedPoint ks))
    (hgeneric : ConnectedSpace ↥(pullback t f))
    (hspecial : ConnectedSpace ↥(pullback s f)) :
    ∃ (Ωη : Type u) (_ : Field Ωη) (_ : IsAlgClosed Ωη)
      (Ωs : Type u) (_ : Field Ωs) (_ : IsAlgClosed Ωs)
      (xη : Spec (.of Ωη) ⟶ pullback t f) (xs : Spec (.of Ωs) ⟶ pullback s f)
      (τ : FiniteEtale.fiber (xη ≫ pullback.snd t f) ≅
        FiniteEtale.fiber (xs ≫ pullback.snd s f))
      (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs)),
      ∀ a, fundamentalGroupHom (pullback.snd s f) xs (sp a) =
        continuousConjAut τ (fundamentalGroupHom (pullback.snd t f) xη a) := by
  obtain ⟨ψ, hψ, _⟩ := exists_localGeometricStalk_specifiedSpecializationLift s t h
  exact exists_familySpecialization_of_connectedFibers f s t h ψ hψ hgeneric hspecial

/-- An arbitrary-base specialization between arbitrary geometric pointing
fields gives an actual continuous specialization map, path, and original
total-space triangle. No geometric lift is supplied as an assumption. -/
theorem exists_generalFamilySpecialization_of_connectedFibers
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {ks kt : Type u} [Field ks] [IsSepClosed ks] [Field kt] [IsSepClosed kt]
    (s : Spec (.of ks) ⟶ S) (t : Spec (.of kt) ⟶ S)
    (h : t (closedPoint kt) ⤳ s (closedPoint ks))
    (hgeneric : ConnectedSpace ↥(pullback t f))
    (hspecial : ConnectedSpace ↥(pullback s f)) :
    ∃ (Ωη : Type u) (_ : Field Ωη) (_ : IsAlgClosed Ωη)
      (Ωs : Type u) (_ : Field Ωs) (_ : IsAlgClosed Ωs)
      (xη : Spec (.of Ωη) ⟶ pullback t f) (xs : Spec (.of Ωs) ⟶ pullback s f)
      (τ : FiniteEtale.fiber (xη ≫ pullback.snd t f) ≅
        FiniteEtale.fiber (xs ≫ pullback.snd s f))
      (sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs)),
      ∀ a, fundamentalGroupHom (pullback.snd s f) xs (sp a) =
        continuousConjAut τ (fundamentalGroupHom (pullback.snd t f) xη a) := by
  let K := AlgebraicClosure kt
  let ι : kt →+* K := algebraMap kt K
  let t' := Spec.map (CommRingCat.ofHom ι) ≫ t
  have ht' : t' (closedPoint K) = t (closedPoint kt) := by
    change t (Spec.map (CommRingCat.ofHom ι) (closedPoint K)) = t (closedPoint kt)
    exact congrArg t (Subsingleton.elim _ _)
  have h' : t' (closedPoint K) ⤳ s (closedPoint ks) := ht'.symm ▸ h
  have hid : f ≫ 𝟙 S = 𝟙 X ≫ f := by rw [Category.comp_id, Category.id_comp]
  have ht : t' ≫ 𝟙 S = Spec.map (CommRingCat.ofHom ι) ≫ t := Category.comp_id _
  have hcart : IsPullback (𝟙 X) f f (𝟙 S) := IsPullback.of_id_fst (f := f)
  let q := familyGeometricFiberMap f f (𝟙 X) (𝟙 S) hid t' t ι ht
  have : (FiniteEtale.pullback q).IsEquivalence :=
    pullback_familyGeometricFiberMap_isEquivalence f f (𝟙 X) (𝟙 S) hid t' t ι ht hcart
  have hgeneric' : ConnectedSpace ↥(pullback t' f) :=
    (FiniteEtale.connectedSpace_iff_of_pullback_full q).mpr hgeneric
  obtain ⟨Ωη, hΩη, hΩηc, Ωs, hΩs, hΩsc, xη, xs, τ, sp, hsp⟩ :=
    exists_familySpecialization_of_specializes_of_connectedFibers
      f s t' h' hgeneric' hspecial
  have hq : q ≫ pullback.snd t f = pullback.snd t' f ≫ 𝟙 X :=
    familyGeometricFiberMap_snd f f (𝟙 X) (𝟙 S) hid t' t ι ht
  have hs : (𝟙 (pullback s f)) ≫ pullback.snd s f = pullback.snd s f ≫ 𝟙 X := by
    rw [Category.id_comp, Category.comp_id]
  have : (FiniteEtale.pullback (𝟙 (pullback s f))).IsEquivalence :=
    by
      have : (finiteEtaleBaseChange (𝟙 (pullback s f))).IsEquivalence :=
        isEquivalence_finiteEtaleBaseChange_of_isIso (𝟙 (pullback s f))
      unfold FiniteEtale.pullback
      infer_instance
  obtain ⟨τ', sp', hsp'⟩ := transportSpecializationThroughFiberComparisons
    q (𝟙 (pullback s f)) (pullback.snd t' f) (pullback.snd s f)
    (pullback.snd t f) (pullback.snd s f) (𝟙 X) hq hs xη xs τ sp hsp
  exact ⟨Ωη, hΩη, hΩηc, Ωs, hΩs, hΩsc,
    xη ≫ q, xs ≫ 𝟙 (pullback s f), τ', sp', hsp'⟩

/-- Specialization over an arbitrary base at the originally supplied
geometric basepoints, assuming connectedness only of the two specified
fibers. The path and triangle refer to the original total space. -/
theorem exists_generalFamilySpecialization_at_points_of_connectedFibers
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    {ks kt : Type u} [Field ks] [IsSepClosed ks] [Field kt] [IsSepClosed kt]
    (s : Spec (.of ks) ⟶ S) (t : Spec (.of kt) ⟶ S)
    (h : t (closedPoint kt) ⤳ s (closedPoint ks))
    (hgeneric : ConnectedSpace ↥(pullback t f))
    (hspecial : ConnectedSpace ↥(pullback s f))
    {Ωη Ωs : Type u} [Field Ωη] [IsSepClosed Ωη] [Field Ωs] [IsSepClosed Ωs]
    (xη : Spec (.of Ωη) ⟶ pullback t f) (xs : Spec (.of Ωs) ⟶ pullback s f) :
    ∃ τ : FiniteEtale.fiber (xη ≫ pullback.snd t f) ≅
        FiniteEtale.fiber (xs ≫ pullback.snd s f),
      ∃ sp : π₁ᵉᵗ(xη) →ₜ* π₁ᵉᵗ(xs), ∀ a,
        fundamentalGroupHom (pullback.snd s f) xs (sp a) =
          continuousConjAut τ (fundamentalGroupHom (pullback.snd t f) xη a) := by
  have : ConnectedSpace ↥(pullback t f) := hgeneric
  have : ConnectedSpace ↥(pullback s f) := hspecial
  obtain ⟨Ωη', hΩη', hΩηc', Ωs', hΩs', hΩsc', yη, ys, τ, sp, hsp⟩ :=
    exists_generalFamilySpecialization_of_connectedFibers f s t h hgeneric hspecial
  exact exists_specialization_at_geometric_basepoints
    (pullback.snd t f) (pullback.snd s f) yη ys xη xs τ sp hsp

end EtaleFundamentalGroups.StrictHenselian
