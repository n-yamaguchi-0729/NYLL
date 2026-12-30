/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.Tauto
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.NonvanishingLocus
public import Nyll.AbelianVarieties.NeronModels.Smoothening.Charts
public import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.RingTheory.Differentials.Basic
public import Nyll.SchemeTheory.RingTheory.Dilatation.BaseChange
public import Nyll.SchemeTheory.RingTheory.Dilatation.Basic
public import Nyll.SchemeTheory.RingTheory.Dilatation.UniversalProperty
public import Nyll.SchemeTheory.RingTheory.Ramification.DVRLength
public import Nyll.SchemeTheory.RingTheory.Smooth.Charts

/-! # Global dilatations and decrease of the smoothness defect -/

@[expose] public section

section

namespace NeronModelInfra.Dilatations.Construction

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

noncomputable section

namespace AffineCharts

open AffineDilatation
open AlgebraicGeometry.Scheme.AffineZariskiSite

section

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Compatibility and uniqueness follow from the chart lift, independently
of the choice of representatives for the restricted ideal and generator. -/
private theorem restrictChart (I : Ideal A) (a : A) (r : A →+* B)
    (J : Ideal B) (b : B) (hI : I.map r = J) (ha : r a = b) :
    ∃! ρ : Ring I a →+* Ring J b,
      ∀ x, ρ (algebraMap A (Ring I a) x) = algebraMap B (Ring J b) (r x) := by
  subst J b
  let : Algebra A B := r.toAlgebra
  obtain ⟨g⟩ := nonempty_chart_map I a B
  have : Subsingleton (Ring I a →ₐ[A] Ring (I.map r) (r a)) :=
    subsingleton_of_regular I a (regular_target I a B)
  refine ⟨g.toRingHom, fun x => (g.commutes x).trans (IsScalarTower.algebraMap_apply A B _ x),
    fun h hh => ?_⟩
  let k : Ring I a →ₐ[A] Ring (I.map r) (r a) :=
    { h with commutes' := fun x => (hh x).trans (IsScalarTower.algebraMap_apply A B _ x).symm }
  exact congrArg AlgHom.toRingHom (Subsingleton.elim k g)

private theorem localizationOnChart [Algebra A B] (I : Ideal A) (a r : A)
    [IsLocalization.Away r B] (J : Ideal B) (b : B)
    (hI : I.map (algebraMap A B) = J) (ha : algebraMap A B a = b)
    (ρ : Ring I a →+* Ring J b)
    (hρ : ∀ x, ρ (algebraMap A (Ring I a) x) = algebraMap B (Ring J b) (algebraMap A B x)) :
    @IsLocalization.Away (Ring I a) _ (algebraMap A (Ring I a) r)
      (Ring J b) _ ρ.toAlgebra := by
  subst J b
  let E := Ring (I.map (algebraMap A B)) (algebraMap A B a)
  let k : Ring I a →ₐ[A] E :=
    { ρ with commutes' := fun x => (hρ x).trans (IsScalarTower.algebraMap_apply A B E x).symm }
  have h := chart_map_isLocalization I a (Submonoid.powers r) B k
  have eq : Algebra.algebraMapSubmonoid (Ring I a) (Submonoid.powers r) =
      Submonoid.powers (algebraMap A (Ring I a) r) := Submonoid.map_powers _ _
  rw [eq] at h
  exact h

private theorem changeGenerator (I : Ideal A) (a b : A) (hb : b ∈ I)
    (eq : Ideal.span {a} = Ideal.span {b}) : Nonempty (Ring I a →ₐ[A] Ring I b) := by
  obtain ⟨reg, principal⟩ := isSMulRegular_and_map_eq_span_singleton I b hb
  have regular : IsSMulRegular (Ring I b) a := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (show b ∈ Ideal.span {a} from
      eq.symm ▸ Ideal.mem_span_singleton_self b)
    intro x y h
    apply reg
    change b • x = b • y
    have hbsmul (z : Ring I b) : b • z = c • a • z :=
      (congrArg (fun r : A => r • z) (hc.trans (mul_comm a c))).trans (mul_smul c a z)
    exact (hbsmul x).trans ((congrArg (fun z : Ring I b => c • z) h).trans (hbsmul y).symm)
  apply (nonempty_algHom_and_subsingleton_of_isSMulRegular I a regular ?_).1
  have same := congrArg (Ideal.map (algebraMap A (Ring I b))) eq
  rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at same
  exact (principal.trans same.symm).le

private theorem unitChart (I : Ideal A) (a : A) (ha : IsUnit a) :
    Function.Bijective (algebraMap A (Ring I a)) := by
  have reg : IsSMulRegular A a := by
    intro x y h
    obtain ⟨v, rfl⟩ := ha
    change (v : A) * x = (v : A) * y at h
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using
      congrArg ((↑(v⁻¹) : A) * ·) h
  obtain ⟨⟨g⟩, _⟩ := nonempty_algHom_and_subsingleton_of_isSMulRegular I a reg
    (by rw [Algebra.algebraMap_self_apply, Ideal.span_singleton_eq_top.mpr ha]; exact le_top)
  have : Subsingleton (Ring I a →ₐ[A] Ring I a) := subsingleton_of_regular I a
    (AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation.BasicProps.isSMulRegular
      I a)
  have right := Subsingleton.elim ((Algebra.ofId A (Ring I a)).comp g) (AlgHom.id A _)
  exact ⟨(show Function.LeftInverse g (algebraMap A (Ring I a)) from g.commutes).injective,
    fun x => ⟨g x, DFunLike.congr_fun right x⟩⟩

end

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R))

theorem sec_mem_asIdeal_iff {U : X.Opens} (aff : IsAffineOpen U) {p : R}
    (hp : IsLocalRing.maximalIdeal R = Ideal.span {p}) (y : X) (hy : y ∈ U) :
    (f.sectionsRingMap U).hom p ∈ (aff.primeIdealOf ⟨y, hy⟩).asIdeal ↔
      f y = IsLocalRing.closedPoint R := by
  have eq : Spec.map (f.sectionsRingMap U) = aff.fromSpec ≫ f :=
    Scheme.TwoAffineOpenCover.specMap_algebraMap_eq_fromSpec_comp f aff
  change p ∈ (Spec.map (f.sectionsRingMap U) (aff.primeIdealOf ⟨y, hy⟩)).asIdeal ↔ _
  have app : Spec.map (f.sectionsRingMap U) (aff.primeIdealOf ⟨y, hy⟩) = f y := by
    rw [eq]
    exact congrArg (fun z : X => f z) (aff.fromSpec_primeIdealOf ⟨y, hy⟩)
  rw [app, ← Ideal.span_singleton_le_iff_mem, ← hp]
  exact ⟨fun h => PrimeSpectrum.ext
    ((IsLocalRing.maximalIdeal.isMaximal R).eq_of_le (f y).isPrime.ne_top h).symm,
    fun h => by rw [h]; exact le_rfl⟩

variable (Z : X.IdealSheafData) (p : R)

private abbrev Chart (U : X.AffineZariskiSite) :=
  Ring (Z.ideal ⟨U.val, U.property⟩) ((f.sectionsRingMap U.val).hom p)

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem transition {U V : X.AffineZariskiSite} (i : V ≤ U) :
    ∃! ρ : Chart f Z p U →+* Chart f Z p V,
      ∀ x, ρ (algebraMap Γ(X, U.val) (Chart f Z p U) x) =
        algebraMap Γ(X, V.val) (Chart f Z p V) ((X.presheaf.map (homOfLE
          (toOpens_mono i)).op).hom x) :=
  restrictChart _ _ _ _ _ (Z.map_ideal (U := ⟨V.val, V.property⟩) (V := ⟨U.val,
    U.property⟩) (toOpens_mono i))
    (congrArg (fun h : CommRingCat.of R ⟶ Γ(X, V.val) => h.hom p)
      (f.sectionsRingMap_comp_map (homOfLE (toOpens_mono i)).op))

private def chartDiagram : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (Chart f Z p (unop U))
  map {U V} i := CommRingCat.ofHom (transition f Z p i.unop.le).exists.choose
  map_id U := by
    ext1
    apply (transition f Z p (le_refl (unop U))).unique
      (transition f Z p (le_refl (unop U))).exists.choose_spec
    intro x
    change algebraMap Γ(X, U.unop.val) (Chart f Z p U.unop) x =
      algebraMap Γ(X, U.unop.val) (Chart f Z p U.unop)
        ((X.presheaf.map (𝟙 (op U.unop.val))).hom x)
    rw [X.presheaf.map_id]
    rfl
  map_comp {U V W} i j := by
    ext1
    apply (transition f Z p (j.unop.le.trans i.unop.le)).unique
      (transition f Z p (j.unop.le.trans i.unop.le)).exists.choose_spec
    intro x
    change (transition f Z p j.unop.le).exists.choose
      ((transition f Z p i.unop.le).exists.choose (algebraMap _ _ x)) = _
    rw [(transition f Z p i.unop.le).exists.choose_spec,
      (transition f Z p j.unop.le).exists.choose_spec]
    congr 1
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private def chartMap : (toOpensFunctor X).op ⋙ X.presheaf ⟶ chartDiagram f Z p where
  app U := CommRingCat.ofHom (algebraMap Γ(X, U.unop.val) (Chart f Z p U.unop))
  naturality {U V} i := by
    ext x
    exact ((transition f Z p i.unop.le).exists.choose_spec x).symm

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem cartesian : (chartMap f Z p).Coequifibered := by
  refine coequifibered_iff_forall_isLocalizationAway.mpr fun U r => ?_
  have : IsLocalization.Away r Γ(X, X.basicOpen r) := U.property.isLocalization_basicOpen r
  exact localizationOnChart (B := Γ(X, X.basicOpen r)) (Z.ideal ⟨U.val, U.property⟩)
    ((f.sectionsRingMap U.val).hom p) r _ _ (Z.map_ideal_basicOpen ⟨U.val, U.property⟩ r)
    (congrArg (fun h : CommRingCat.of R ⟶ Γ(X, X.basicOpen r) => h.hom p)
      (f.sectionsRingMap_comp_map (homOfLE (X.basicOpen_le r)).op))
    (transition f Z p (U.basicOpen_le r)).exists.choose
    (transition f Z p (U.basicOpen_le r)).exists.choose_spec

end AffineCharts
end
end NeronModelInfra.Dilatations.Construction

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Dilatations.Construction.AffineCharts
open AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation
open AlgebraicGeometry.Scheme.AffineZariskiSite

universe u

theorem exists_isAffineHom_isIso_morphismRestrict_iso_affineDilatation_of_isClosed
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f]
    (Y : Set X) (hY : IsClosed Y) (hYs : ∀ y ∈ Y, f y = IsLocalRing.closedPoint R) :
    ∃ (D : Scheme.{u}) (p : D ⟶ X),
      IsAffineHom p ∧ LocallyOfFiniteType p ∧
      (∀ W : X.Opens, (∀ x ∈ W, f x ≠ IsLocalRing.closedPoint R) → IsIso (p ∣_ W)) ∧
      (∀ d : D, f (p d) = IsLocalRing.closedPoint R → p d ∈ Y) ∧
      (∀ (U : X.Opens) (hU : IsAffineOpen U) (π : R),
        IsLocalRing.maximalIdeal R = Ideal.span {π} →
        ∃ e : (↑(p ⁻¹ᵁ U) : Scheme.{u}) ≅
            Spec (CommRingCat.of (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y :
                X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π))))),
          (p ⁻¹ᵁ U).ι ≫ p = e.hom ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (AffineDilatation.Ring
              (PrimeSpectrum.vanishingIdeal ((fun y : U => hU.primeIdealOf y) '' {y : U | (y :
                X) ∈ Y}))
              ((X.presheaf.map (homOfLE le_top).op).hom
                (f.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom π)))))) ≫
                  hU.fromSpec) := by
  classical
  obtain ⟨p, irr⟩ := IsDiscreteValuationRing.exists_irreducible R
  let Z := Scheme.IdealSheafData.vanishingIdeal (⟨Y, hY⟩ : TopologicalSpace.Closeds X)
  let G : (directedCover X).RelativeGluingData := relativeGluingData (cartesian f Z p)
  have direct (C : X.OpenCover) [Category C.I₀] [C.LocallyDirected] [Quiver.IsThin C.I₀]
      (data : C.RelativeGluingData) :
      (data.functor ⋙ Scheme.forget).IsLocallyDirected := inferInstance
  have : (G.functor ⋙ Scheme.forget).IsLocallyDirected := direct (directedCover X) G
  let v := G.toBase
  let j (U : X.AffineZariskiSite) : Spec (.of (Chart f Z p U)) ⟶ G.glued := G.cover.f U
  let r (U : X.AffineZariskiSite) := algebraMap Γ(X, U.val) (Chart f Z p U)
  have opened (U : X.AffineZariskiSite) : IsOpenImmersion (j U) := G.cover.map_prop U
  have factor (U : X.AffineZariskiSite) :
      j U ≫ v = Spec.map (CommRingCat.ofHom (r U)) ≫ U.property.fromSpec := colimit.ι_desc _ _
  have pre (U : X.AffineZariskiSite) : v ⁻¹ᵁ U.val = (j U).opensRange := by
    have eq := G.toBase_preimage_eq_opensRange_ι U
    change v ⁻¹ᵁ U.val.ι.opensRange = (j U).opensRange at eq
    rwa [Scheme.Opens.opensRange_ι] at eq
  have ideal (U : X.AffineZariskiSite) :
      PrimeSpectrum.vanishingIdeal (U.property.primeIdealOf '' {z : U.val | z.val ∈ Y}) =
        Z.ideal ⟨U.val, U.property⟩ := by
    have eq : (⟨closure Y, isClosed_closure⟩ : TopologicalSpace.Closeds X) = ⟨Y, hY⟩ :=
      SetLike.coe_injective hY.closure_eq
    rw [chartVanishingIdeal, eq]
  have inCenter (U : X.AffineZariskiSite) {a : R}
      (ha : IsLocalRing.maximalIdeal R = Ideal.span {a}) :
      (f.sectionsRingMap U.val).hom a ∈ Z.ideal ⟨U.val, U.property⟩ := by
    rw [← ideal U, PrimeSpectrum.mem_vanishingIdeal]
    rintro _ ⟨z, hz, rfl⟩
    exact (sec_mem_asIdeal_iff f U.property ha z.val z.property).mpr (hYs _ hz)
  have presentation (U : X.AffineZariskiSite) :
      ∃ e : (v ⁻¹ᵁ U.val).toScheme ≅ Spec (.of (Chart f Z p U)),
        e.hom ≫ j U = (v ⁻¹ᵁ U.val).ι := by
    have eq : Set.range (v ⁻¹ᵁ U.val).ι = Set.range (j U) := by
      rw [Scheme.Opens.range_ι, pre U, Scheme.Hom.coe_opensRange]
    exact ⟨IsOpenImmersion.isoOfRangeEq _ _ eq, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  refine ⟨_, v, ⟨?_⟩, ?_, ?_, ?_, ?_⟩
  · intro U aff
    rw [pre ⟨U, aff⟩]
    have : IsOpenImmersion (j ⟨U, aff⟩) := opened _
    exact isAffineOpen_opensRange (j ⟨U, aff⟩)
  · have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have source (P : MorphismProperty Scheme.{u})
        (Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop)
        [HasRingHomProperty P Q] : IsZariskiLocalAtSource P := inferInstance
    have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} := source _ RingHom.FiniteType
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) G.cover fun U => ?_
    change X.AffineZariskiSite at U
    change LocallyOfFiniteType (j U ≫ v)
    have : IsNoetherianRing Γ(X, U.val) :=
      IsLocallyNoetherian.component_noetherian ⟨U.val, U.property⟩
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (r U))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr
        (AffineDilatation.finiteType_of_fg _ _ (IsNoetherian.noetherian _))
    rw [factor]
    infer_instance
  · intro W avoid
    let C := (W : Scheme.{u}).affineCover
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
      (fun i => (C.f i).opensRange) C.iSup_opensRange fun i => ?_
    let V := (C.f i).opensRange
    let U : X.AffineZariskiSite :=
      ⟨W.ι ''ᵁ V, (isAffineOpen_opensRange (C.f i)).image_of_isOpenImmersion W.ι⟩
    rw [(MorphismProperty.isomorphisms Scheme.{u}).arrow_mk_iso_iff
      (morphismRestrictRestrict v W V)]
    change IsIso (v ∣_ U.val)
    have invert : IsUnit ((f.sectionsRingMap U.val).hom p) := by
      rw [← Ideal.span_singleton_eq_top]
      by_contra proper
      obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ proper
      let q : PrimeSpectrum Γ(X, U.val) := ⟨m, hm.isPrime⟩
      have mem := U.property.fromSpec_mem q
      have inside : U.val ≤ W := by rintro _ ⟨z, _, rfl⟩; exact z.property
      apply avoid _ (inside mem)
      apply (sec_mem_asIdeal_iff f U.property irr.maximalIdeal_eq _ mem).mp
      rw [U.property.primeIdealOf_fromSpec]
      exact (Ideal.span_singleton_le_iff_mem m).mp le
    have : IsIso (Spec.map (CommRingCat.ofHom (r U))) := by
      have bij := unitChart (Z.ideal ⟨U.val, U.property⟩) _ invert
      change IsIso (Spec.map (RingEquiv.ofBijective _ bij).toCommRingCatIso.hom)
      infer_instance
    obtain ⟨e, he⟩ := presentation U
    have eq : v ∣_ U.val = e.hom ≫ Spec.map (CommRingCat.ofHom (r U)) ≫ U.property.isoSpec.inv := by
      rw [← cancel_mono U.val.ι, morphismRestrict_ι, ← he, Category.assoc, factor,
        Category.assoc, Category.assoc]
      rfl
    rw [eq]
    infer_instance
  · intro d hd
    obtain ⟨U, z, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective G.functor d
    change X.AffineZariskiSite at U
    change Spec (.of (Chart f Z p U)) at z
    let q := Spec.map (CommRingCat.ofHom (r U)) z
    have eq : v (j U z) = U.property.fromSpec q :=
      congrArg (fun m : Spec (.of (Chart f Z p U)) ⟶ X => m z) (factor U)
    change f (v (j U z)) = _ at hd
    change v (j U z) ∈ Y
    rw [eq] at hd ⊢
    have atPrime := (sec_mem_asIdeal_iff f U.property irr.maximalIdeal_eq _
      (U.property.fromSpec_mem q)).mpr hd
    have hq := U.property.primeIdealOf_fromSpec q (U.property.fromSpec_mem q)
    have hpq : (f.sectionsRingMap U.val).hom p ∈ q.asIdeal :=
      (congrArg (fun t : PrimeSpectrum Γ(X, U.val) =>
        (f.sectionsRingMap U.val).hom p ∈ t.asIdeal) hq).mp atPrime
    have incl : Z.ideal ⟨U.val, U.property⟩ ≤ (z.asIdeal.comap (r U)) := by
      rw [← Ideal.map_le_iff_le_comap]
      exact (AffineDilatation.isSMulRegular_and_map_eq_span_singleton _ _
        (inCenter U irr.maximalIdeal_eq)).2.le.trans
          ((Ideal.span_singleton_le_iff_mem z.asIdeal).mpr hpq)
    let S : Set (PrimeSpectrum Γ(X, U.val)) := U.property.fromSpec ⁻¹' Y
    have closed : IsClosed S := hY.preimage U.property.fromSpec.continuous
    have equal : Z.ideal ⟨U.val, U.property⟩ = PrimeSpectrum.vanishingIdeal S :=
      Scheme.IdealSheafData.vanishingIdeal_ideal _ _
    change q ∈ S
    rw [← closed.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, ← equal]
    exact incl
  · intro V aff a ha
    let U : X.AffineZariskiSite := ⟨V, aff⟩
    let I := Z.ideal ⟨V, aff⟩
    let t := (f.sectionsRingMap V).hom
    have span : Ideal.span {t p} = Ideal.span {t a} := by
      have eq := congrArg (Ideal.map t) (irr.maximalIdeal_eq.symm.trans ha)
      rwa [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton] at eq
    obtain ⟨g⟩ := changeGenerator I (t p) (t a) (inCenter U ha) span
    obtain ⟨h⟩ := changeGenerator I (t a) (t p) (inCenter U irr.maximalIdeal_eq) span.symm
    have unique (c : Γ(X, V)) :
        Subsingleton (AffineDilatation.Ring I c →ₐ[Γ(X, V)] AffineDilatation.Ring I c) :=
      AffineDilatation.subsingleton_of_regular I c
        (BasicProps.isSMulRegular I c)
    let E := AlgEquiv.ofAlgHom h g (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    let k := Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op
    obtain ⟨e, he⟩ := presentation U
    have same : PrimeSpectrum.vanishingIdeal (aff.primeIdealOf '' {z : V | z.val ∈ Y}) = I :=
      ideal U
    rw [same]
    refine ⟨e ≪≫ k, ?_⟩
    have base : k.hom ≫ Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, V) (AffineDilatation.Ring I (t a)))) =
        Spec.map (CommRingCat.ofHom (r U)) := by
      change Spec.map (CommRingCat.ofHom E.toRingEquiv.toRingHom) ≫ _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun q => Spec.map (CommRingCat.ofHom q))
        (RingHom.ext fun c => E.commutes c)
    change (v ⁻¹ᵁ U.val).ι ≫ v = (e.hom ≫ k.hom) ≫ _ ≫ U.property.fromSpec
    rw [← he, Category.assoc, factor, Category.assoc]
    erw [reassoc_of% base]

end NeronModelInfra
end

section

namespace NeronModelInfra.Dilatations.DefectDecrease

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra TensorProduct

universe u

open KaehlerDifferential IsLocalRing

noncomputable section

namespace JacobiLength

open NeronModelInfra.SmootheningBounds.NeronSmootheningBound
  (pointTower length_after_etale)

theorem smoothnessDefect_Spec_eq {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
    {R' : Type u} [CommRing R'] [IsLocalRing R'] (φ : A →+* R') :
    let : Algebra A R' := φ.toAlgebra
    smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A))) (Spec.map
      (CommRingCat.ofHom φ)) =
      Module.length R' (Submodule.torsion R' (R' ⊗[A] Ω[A⁄R])) := by
  intro eval
  let a := Spec.map (CommRingCat.ofHom φ)
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  let x := a (closedPoint R')
  let O := (Spec (.of A)).presheaf.stalk x
  let base : Algebra A O := stalkAlgebra (𝟙 (Spec (.of A))) x
  let : Algebra R O := stalkAlgebra f x
  let : Algebra O R' := pointAlgebra a
  have : IsScalarTower A O R' := pointTower (𝟙 _) a (Category.comp_id a)
  have : IsScalarTower R A O := by
    apply IsScalarTower.of_algebraMap_eq'
    have eq : CommRingCat.ofHom (stalkAlgebraMap f x) =
        CommRingCat.ofHom (algebraMap R A) ≫ CommRingCat.ofHom (stalkAlgebraMap (𝟙 _) x) := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (algebraMap R O)) =
        Spec.map (CommRingCat.ofHom (algebraMap A O)) ≫ f
      rw [← fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra f x,
        ← fromSpecStalk_comp_eq_specMap_algebraMap_stalkAlgebra (𝟙 _) x, Category.comp_id]
    exact congrArg CommRingCat.Hom.hom eq
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization.AtPrime O x.asIdeal := by
    unfold base stalkAlgebra
    erw [stalkAlgebraMap_id A x]
    exact StructureSheaf.IsLocalization.to_stalk A x
  have : Algebra.FormallyEtale A O := Algebra.FormallyEtale.of_isLocalization x.asIdeal.primeCompl
  exact length_after_etale R A O R'

open scoped Pointwise
open AbelianVarieties.NOSProofs.DVRLatticeLength.LatticeDrop
open NeronModelInfra.SmootheningBounds.NeronSmootheningBound (length_torsion_eq_of_equiv)

/-- Compare two relation lattices by embedding the new ambient module in the old one.
The old relations vanish modulo the uniformizer in the image lattice. -/
private theorem latticeComparison
    {S M L : Type u} [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [NoZeroSMulDivisors S M]
    [AddCommGroup L] [Module S L]
    (p : S) (hp : Irreducible p) (T : L →ₗ[S] M) (inj : Function.Injective T)
    (N : Submodule S M) (Q : Submodule S L)
    (small : N ≤ p • Q.map T) (large : Q.map T ≤ sat N) :
    Module.length S (Submodule.torsion S (L ⧸ Q)) + 1 ≤
      max 1 (Module.length S (Submodule.torsion S (M ⧸ N))) := by
  let P := Q.map T
  let F := LinearMap.range T
  let e := LinearEquiv.ofInjective T inj
  have rel : Q.map e.toLinearMap = P.comap F.subtype := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Submodule.mem_map_of_mem hx
    · rintro ⟨x, hx, eq⟩
      exact ⟨x, hx, Subtype.ext eq⟩
  rw [length_torsion_eq_of_equiv (Submodule.Quotient.equiv _ _ e rel),
    length_torsion_quot, length_torsion_quot_top]
  have inside : P ≤ F ⊓ sat P :=
    le_inf (fun _ ⟨x, _, eq⟩ => ⟨x, eq⟩) (le_sat _)
  have bound : F ⊓ sat P ≤ sat N := by
    intro x hx
    obtain ⟨a, ha, ax⟩ := mem_sat.mp hx.2
    obtain ⟨b, hb, bx⟩ := mem_sat.mp (large ax)
    exact mem_sat.mpr ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩
  have : Module.Finite S P := Module.Finite.of_injective P.subtype P.injective_subtype
  have : Module.Free S P := Module.free_of_finite_type_torsion_free'
  by_cases h : Module.finrank S P = 0
  · have bot : P = ⊥ := by
      have : Subsingleton P := (Module.finrank_eq_zero_iff_of_free S P).mp h
      exact (Submodule.eq_bot_iff P).mpr fun x hx =>
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 0)
    have zero : F ⊓ sat P = P := by
      refine le_antisymm (fun x hx => ?_) inside
      obtain ⟨a, ha, ax⟩ := mem_sat.mp hx.2
      rw [bot, Submodule.mem_bot] at ax ⊢
      exact (smul_eq_zero.mp ax).resolve_left ha
    have : Subsingleton (SQ P P) :=
      Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
    rw [zero, Module.length_eq_zero, zero_add]
    exact le_max_left _ _
  have pp : p • P ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    exact P.smul_mem _ hx
  have one : 1 ≤ Module.length S (SQ (p • P) P) := by
    have eq : (p • P).comap P.subtype = p • (⊤ : Submodule S P) := by
      ext x
      constructor
      · rintro ⟨y, hy, eq⟩
        exact ⟨⟨y, hy⟩, trivial, Subtype.ext eq⟩
      · rintro ⟨y, -, rfl⟩
        exact ⟨y.val, y.property, rfl⟩
    have mx : (Ideal.span {p} : Ideal S).IsMaximal :=
      (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hp ▸
        IsLocalRing.maximalIdeal.isMaximal S
    unfold SQ
    rw [eq, length_quot_smul_top_of_free p mx]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  apply le_max_of_le_right
  rw [length_SQ_add N P _ (small.trans pp) large, add_comm _ 1]
  apply add_le_add
  · rw [length_SQ_add N _ _ small pp]
    exact one.trans le_add_self
  · rw [length_SQ_add P _ _ inside bound]
    exact le_self_add

private theorem tensorScalar {S A : Type u} [CommRing S] [CommRing A] [Algebra A S]
    {V : Type u} [AddCommGroup V] [Module A V] (a : A) (v : V) :
    ((1 : S) ⊗ₜ[A] (a • v) : S ⊗[A] V) = algebraMap A S a • ((1 : S) ⊗ₜ[A] v) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    smul_eq_mul, mul_one]

private theorem center_comap_saturated
    {R A C Ag : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing A] [CommRing C] [CommRing Ag] [Algebra R A] [Algebra R C]
    [Algebra R Ag] [Algebra A Ag] [Algebra C Ag]
    [IsScalarTower R A Ag] [IsScalarTower R C Ag]
    (g : A) [IsLocalization.Away g Ag] (J : Ideal A) (JC : Ideal C)
    (hJC : Ideal.comap (algebraMap C Ag) (J.map (algebraMap A Ag)) = JC)
    (hN : ∀ g₀ : A,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R'']
        [Algebra R R''] [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : A →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g₀ ∈ (IsLocalRing.maximalIdeal R'').comap c) → g₀ ∈ J) :
    ∀ g₀ : C,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : C →ₐ[R] R'', RingHom.ker (algebraMap C Ag) ≤ RingHom.ker c.toRingHom →
          JC ≤ (IsLocalRing.maximalIdeal R'').comap c → g₀ ∈ (IsLocalRing.maximalIdeal
            R'').comap c) →
      g₀ ∈ JC := by
  intro x test
  rw [← hJC, Ideal.mem_comap]
  obtain ⟨⟨a, d⟩, eq⟩ := IsLocalization.surj (Submonoid.powers g) (algebraMap C Ag x)
  have num : a * g ∈ J := by
    apply hN
    intro S _ _ _ _ _ index c hc
    rw [Ideal.mem_comap, map_mul]
    by_cases bad : c g ∈ maximalIdeal S
    · exact Ideal.mul_mem_left _ _ bad
    apply Ideal.mul_mem_right
    have unit : IsUnit (c.toRingHom g) := IsLocalRing.notMem_maximalIdeal.mp bad
    let l : Ag →+* S := IsLocalization.Away.lift g unit
    have comp : l.comp (algebraMap A Ag) = c.toRingHom :=
      RingHom.ext (IsLocalization.Away.lift_eq g unit)
    let b : Ag →ₐ[R] S :=
      { toRingHom := l
        commutes' := fun r => by
          change l (algebraMap R Ag r) = _
          rw [IsScalarTower.algebraMap_apply R A Ag, ← RingHom.comp_apply, comp]
          exact c.commutes r }
    have ok : J.map (algebraMap A Ag) ≤ (maximalIdeal S).comap l := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, comp]
      exact hc
    have hx : l (algebraMap C Ag x) ∈ maximalIdeal S :=
      test S index (b.comp (IsScalarTower.toAlgHom R C Ag))
        (fun y hy => RingHom.mem_ker.mpr (show l (algebraMap C Ag y) = 0 by
          rw [RingHom.mem_ker.mp hy, map_zero]))
        (by rw [← hJC]; exact fun y hy => ok hy)
    have na := congrArg l eq
    rw [map_mul, ← RingHom.comp_apply l (algebraMap A Ag) a, comp] at na
    have ha := Ideal.mul_mem_right (l (algebraMap A Ag d)) (maximalIdeal S) hx
    rw [na] at ha
    exact ha
  have unit : IsUnit (algebraMap A Ag d * algebraMap A Ag g) :=
    (IsLocalization.map_units Ag d).mul
      (IsLocalization.map_units Ag (⟨g, 1, pow_one _⟩ : Submonoid.powers g))
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp unit
  have inJ := Ideal.mem_map_of_mem (algebraMap A Ag) num
  rw [map_mul, ← eq, mul_assoc] at inJ
  have out := Ideal.mul_mem_right t _ inJ
  rwa [mul_assoc, ht, mul_one] at out

/-- A smooth presentation with quadratic relations decreases the differential torsion length. -/
private theorem length_torsion_decrease_of_smooth_presentation
    {R C A C' B S : Type u} [CommRing R] [CommRing C] [CommRing A] [CommRing C']
    [CommRing B] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    [Algebra R C'] [Algebra C C'] [IsScalarTower R C C']
    [Algebra R B] [Algebra C' B] [IsScalarTower R C' B]
    [Algebra C S] [Algebra A S] [IsScalarTower C A S]
    [Algebra C' S] [Algebra B S] [IsScalarTower C' B S] [IsScalarTower C C' S]
    (π : R) (πS : S) (hπirr : Irreducible πS)
    (hπS : algebraMap C' S (algebraMap R C' π) = πS)
    (J : Ideal C) (hIJ2 : RingHom.ker (algebraMap C A) ≤ J ^ 2)
    (hJmap : J.map (algebraMap C C') = Ideal.span {algebraMap R C' π})
    (hreg : ∀ x : B, algebraMap C' B (algebraMap R C' π) ^ 2 * x = 0 → x = 0)
    (hkill : ∀ f : RingHom.ker (algebraMap C A), algebraMap C' B (algebraMap C C' (f : C)) = 0)
    (hker : ∀ x, algebraMap C' B x = 0 ↔ ∃ ν : ℕ, (algebraMap R C' π) ^ ν * x ∈
      (RingHom.ker (algebraMap C A)).map (algebraMap C C'))
    (hsurj : Function.Surjective (algebraMap C A))
    (hsurj' : Function.Surjective (algebraMap C' B))
    (r n : ℕ) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (b' : Module.Basis (Fin r ⊕ Fin n) C' Ω[C'⁄R])
    (hmap_y : ∀ i, KaehlerDifferential.map R R C C' (b (Sum.inl i)) = b' (Sum.inl i))
    (hmap_z : ∀ j, KaehlerDifferential.map R R C C' (b (Sum.inr j)) =
      algebraMap R C' π • b' (Sum.inr j)) :
    Module.length S (Submodule.torsion S (S ⊗[B] Ω[B⁄R])) + 1 ≤
      max 1 (Module.length S (Submodule.torsion S (S ⊗[A] Ω[A⁄R]))) := by
  classical
  let M := S ⊗[C] Ω[C⁄R]
  let L := S ⊗[C'] Ω[C'⁄R]
  let u := Algebra.TensorProduct.basis S b
  let v := Algebra.TensorProduct.basis S b'
  have : Module.Free S M := Module.Free.of_basis u
  have : Module.Free S L := Module.Free.of_basis v
  have : NoZeroSMulDivisors S M := ⟨fun h => smul_eq_zero.mp h⟩
  have : Module.Finite S M := Module.Finite.of_basis u
  let forward : M →ₗ[S] L :=
    ((KaehlerDifferential.mapBaseChange R C C').baseChange S).comp
      (TensorProduct.AlgebraTensorModule.cancelBaseChange C C' S S Ω[C⁄R]).symm.toLinearMap
  have action (m : Ω[C⁄R]) :
      forward ((1 : S) ⊗ₜ[C] m) = (1 : S) ⊗ₜ[C'] KaehlerDifferential.map R R C C' m := by
    change (1 : S) ⊗ₜ[C'] KaehlerDifferential.mapBaseChange R C C' (1 ⊗ₜ[C] m) = _
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul]
  have tangent (i : Fin r) : forward (u (.inl i)) = v (.inl i) := by
    simp only [u, v, Algebra.TensorProduct.basis_apply, action, hmap_y]
  have normal (j : Fin n) : forward (u (.inr j)) = πS • v (.inr j) := by
    simp only [u, v, Algebra.TensorProduct.basis_apply, action, hmap_z, tensorScalar, hπS]
  -- The complementary scaling multiplies the tangent directions, leaving the normals fixed.
  let T : L →ₗ[S] M := v.constr S
    (Sum.elim (fun i => πS • u (.inl i)) (fun j => u (.inr j)))
  have left : T.comp forward = πS • LinearMap.id := by
    apply u.ext
    rintro (i|j) <;> simp only [LinearMap.comp_apply, tangent, normal, T,
      Module.Basis.constr_basis, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply,
      LinearMap.id_apply]
  have right : forward.comp T = πS • LinearMap.id := by
    apply v.ext
    rintro (i|j) <;> simp only [LinearMap.comp_apply, T, tangent, normal,
      Module.Basis.constr_basis, Sum.elim_inl, Sum.elim_inr, map_smul, LinearMap.smul_apply,
      LinearMap.id_apply]
  have inj : Function.Injective T := by
    intro x y h
    apply smul_right_injective L hπirr.ne_zero
    exact (DFunLike.congr_fun right x).symm.trans
      ((congrArg forward h).trans (DFunLike.congr_fun right y))
  let I := RingHom.ker (algebraMap C A)
  let K := RingHom.ker (algebraMap C' B)
  let d (f : C) : M := (1 : S) ⊗ₜ[C] D R C f
  let δ (f : C') : L := (1 : S) ⊗ₜ[C'] D R C' f
  let N := Submodule.span S (Set.range fun f : I => d f)
  let Q := Submodule.span S (Set.range fun f : K => δ f)
  have transfer (f : C) : T (δ (algebraMap C C' f)) = πS • d f := by
    have eq : forward (d f) = δ (algebraMap C C' f) := by
      simp only [d, δ, action, KaehlerDifferential.map_D]
    rw [← eq]
    exact DFunLike.congr_fun left (d f)
  have product (a x : C') (hx : algebraMap C' B x = 0) :
      δ (a * x) = algebraMap C' S a • δ x := by
    have zero : algebraMap C' S x = 0 := by
      rw [IsScalarTower.algebraMap_apply C' B S, hx, map_zero]
    simp only [δ, Derivation.leibniz, TensorProduct.tmul_add, tensorScalar, zero,
      zero_smul, add_zero]
  obtain ⟨old⟩ :=
    KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
      (R := R) (R' := S) (C := C) (A := A) hsurj
  obtain ⟨new⟩ :=
    KaehlerDifferential.nonempty_baseChange_linearEquiv_quotient_span_tmul_D_of_surjective
      (R := R) (R' := S) (C := C') (A := B) hsurj'
  rw [length_torsion_eq_of_equiv old, length_torsion_eq_of_equiv new]
  refine latticeComparison πS hπirr T inj N Q ?_ ?_
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    have div : algebraMap C C' f.val ∈ (J ^ 2).map (algebraMap C C') :=
      Ideal.mem_map_of_mem _ (hIJ2 f.property)
    rw [Ideal.map_pow, hJmap, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at div
    obtain ⟨y, hy⟩ := div
    have ky : algebraMap C' B y = 0 := by
      apply hreg
      rw [← map_pow, ← map_mul, ← hy]
      exact hkill f
    refine ⟨T (δ y), ⟨δ y, Submodule.subset_span ⟨⟨y, ky⟩, rfl⟩, rfl⟩, ?_⟩
    have step := transfer f
    rw [hy, product _ _ ky, map_smul, map_pow, hπS, pow_two, mul_smul] at step
    exact smul_right_injective M hπirr.ne_zero step
  · have ideal (x : C') (hx : x ∈ I.map (algebraMap C C')) :
        algebraMap C' B x = 0 ∧ T (δ x) ∈ N := by
      refine Submodule.span_induction
        (p := fun x _ => algebraMap C' B x = 0 ∧ T (δ x) ∈ N) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨f, hf, rfl⟩
        rw [transfer]
        exact ⟨hkill ⟨f,hf⟩, N.smul_mem _ (Submodule.subset_span ⟨⟨f,hf⟩, rfl⟩)⟩
      · refine ⟨map_zero _, ?_⟩
        change T ((1 : S) ⊗ₜ[C'] D R C' 0) ∈ N
        rw [map_zero, TensorProduct.tmul_zero, map_zero]
        exact N.zero_mem
      · rintro x y - - ⟨hx, dx⟩ ⟨hy, dy⟩
        exact ⟨by rw [map_add, hx, hy, add_zero], by
          simpa only [δ, map_add, TensorProduct.tmul_add] using N.add_mem dx dy⟩
      · rintro a x - ⟨hx, dx⟩
        rw [smul_eq_mul, product a x hx, map_smul]
        exact ⟨by rw [map_mul, hx, mul_zero], N.smul_mem _ dx⟩
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    have kx := RingHom.mem_ker.mp x.property
    obtain ⟨m, hm⟩ := (hker x.val).mp kx
    have eq := (ideal _ hm).2
    rw [product _ _ kx, map_smul, map_pow, hπS] at eq
    exact mem_sat.mpr ⟨πS ^ m, pow_ne_zero _ hπirr.ne_zero, eq⟩

private theorem square_regular_on_chart
    {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra R C] [Algebra C B] [IsScalarTower R C B]
    (π : R) (regular : IsSMulRegular B (algebraMap R A π)) (x : B)
    (hx : algebraMap C B (algebraMap R C π) ^ 2 * x = 0) : x = 0 := by
  apply regular.pow 2
  change (algebraMap R A π) ^ 2 • x = (algebraMap R A π) ^ 2 • (0 : B)
  rw [smul_zero, Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply R A B,
    IsScalarTower.algebraMap_apply R C B]
  exact hx

private theorem relation_vanishes_on_chart
    {C A D B : Type u} [CommRing C] [CommRing A] [CommRing D] [CommRing B]
    [Algebra C A] [Algebra C D] [Algebra C B] [Algebra A B] [Algebra D B]
    [IsScalarTower C A B] [IsScalarTower C D B] (f : RingHom.ker (algebraMap C A)) :
    algebraMap D B (algebraMap C D (f : C)) = 0 := by
  rw [← IsScalarTower.algebraMap_apply C D B, IsScalarTower.algebraMap_apply C A B,
    RingHom.mem_ker.mp f.property, map_zero]

private theorem length_decrease_on_chart
    {R C A B S : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing C] [CommRing A] [CommRing B]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R C] [Algebra.Smooth R C] [Algebra R A] [Algebra C A] [IsScalarTower R C A]
    [Algebra R B] [Algebra C B] [Algebra A B] [IsScalarTower R A B] [IsScalarTower C A B]
    [Algebra C S] [Algebra A S] [Algebra B S] [IsScalarTower C A S]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π}) (πS : S) (irr : Irreducible πS)
    (hθ : Function.Surjective (algebraMap C A))
    {r n : ℕ} (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hby : ∀ i, b (Sum.inl i) = D R C (y i)) (hbz : ∀ j, b (Sum.inr j) = D R C (z j))
    (quadratic : RingHom.ker (algebraMap C A) ≤
      Ideal.span (insert (algebraMap R C π) (Set.range z)) ^ 2)
    (regular : IsSMulRegular B (algebraMap R A π)) :
    let c := algebraMap R C π
    let I := Ideal.span (insert c (Set.range z))
    let C₁ := AffineDilatation.Ring I c
    ∀ [Algebra C₁ B] [IsScalarTower C C₁ B] [IsScalarTower R C₁ B]
      [Algebra C₁ S] [IsScalarTower C₁ B S] [IsScalarTower C C₁ S],
      algebraMap C₁ S (algebraMap R C₁ π) = πS →
      (∀ x, algebraMap C₁ B x = 0 ↔ ∃ ν : ℕ, (algebraMap R C₁ π) ^ ν * x ∈
        (RingHom.ker (algebraMap C A)).map (algebraMap C C₁)) →
      Function.Surjective (algebraMap C₁ B) →
      Module.length S (Submodule.torsion S (S ⊗[B] Ω[B⁄R])) + 1 ≤
        max 1 (Module.length S (Submodule.torsion S (S ⊗[A] Ω[A⁄R]))) := by
  intro c I C₁ _ _ _ _ _ _ hπS kernel onto
  obtain ⟨v, vy, vz⟩ :=
    AffineDilatation.exists_basis_kaehlerDifferential_of_smooth_of_basis π hπ y z b hby hbz
  refine length_torsion_decrease_of_smooth_presentation
    (R := R) (C := C) (A := A) (C' := C₁) (B := B) (S := S)
    π πS irr hπS I quadratic ?_ ?_ ?_
    kernel hθ onto r n b v ?_ ?_
  · rw [IsScalarTower.algebraMap_apply R C C₁]
    exact (AffineDilatation.isSMulRegular_and_map_eq_span_singleton I c
      (Ideal.subset_span (Set.mem_insert _ _))).2
  · exact square_regular_on_chart (A := A) (B := B) (C := C₁) π regular
  · exact relation_vanishes_on_chart (C := C) (A := A) (D := C₁) (B := B)
  · intro i
    rw [hby, KaehlerDifferential.map_D, vy]
  · intro j
    rw [hbz, KaehlerDifferential.map_D, vz]

/-- Comparison on a fixed principal open with a smooth quadratic presentation. -/
private theorem defect_decrease_on_chart
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {A : Type u} [CommRing A] [Algebra R A]
    (J : Ideal A) (hπJ : algebraMap R A π ∈ J)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (hR' : IsIndexOneExtension R R')
    (φ : A →ₐ[R] R')
    (φ' : AffineDilatation.Ring J (algebraMap R A π) →ₐ[R] R')
    (hφ' : ∀ a : A, φ' (algebraMap A (AffineDilatation.Ring J (algebraMap R A π)) a) = φ a)
    (g : A) (hg : φ g ∉ IsLocalRing.maximalIdeal R')
    {C : Type u} [CommRing C] [Algebra R C] [Algebra.Smooth R C]
    [Algebra C (Localization.Away g)] [IsScalarTower R C (Localization.Away g)]
    (hθ : Function.Surjective (algebraMap C (Localization.Away g)))
    {r n : ℕ} (y : Fin r → C) (z : Fin n → C) (b : Module.Basis (Fin r ⊕ Fin n) C Ω[C⁄R])
    (hby : ∀ i, b (Sum.inl i) = D R C (y i)) (hbz : ∀ j, b (Sum.inr j) = D R C (z j))
    (hJC : Ideal.comap (algebraMap C (Localization.Away g))
        (J.map (algebraMap A (Localization.Away g))) =
      Ideal.span (insert (algebraMap R C π) (Set.range z)))
    (quadratic : RingHom.ker (algebraMap C (Localization.Away g)) ≤
      Ideal.span (insert (algebraMap R C π) (Set.range z)) ^ 2) :
    smoothnessDefect
        (Spec.map (CommRingCat.ofHom (algebraMap R (AffineDilatation.Ring J (algebraMap R A π)))))
        (Spec.map (CommRingCat.ofHom φ'.toRingHom)) + 1 ≤
      max 1 (smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom φ.toRingHom)))  := by
  classical
  let Ag := Localization.Away g
  let I := Ideal.span (insert (algebraMap R C π) (Set.range z))
  let a := algebraMap R A π
  let c := algebraMap R C π
  let A₁ := AffineDilatation.Ring J a
  let C₁ := AffineDilatation.Ring I c
  let B := AffineDilatation.Ring (J.map (algebraMap A Ag)) (algebraMap A Ag a)
  have image : I.map (algebraMap C Ag) = J.map (algebraMap A Ag) := by
    rw [show I = _ from hJC.symm, Ideal.map_comap_of_surjective _ hθ]
  have quotient := AffineDilatation.exists_algHom_surjective_ker_iff_of_surjective π hθ I
  rw [image, IsScalarTower.algebraMap_apply R A Ag π] at quotient
  obtain ⟨q, onto, kernel⟩ := quotient
  obtain ⟨l⟩ := AffineDilatation.nonempty_chart_map J a Ag
  let : Algebra A₁ B := l.toRingHom.toAlgebra
  let : Algebra C₁ B := q.toRingHom.toAlgebra
  have : IsScalarTower A A₁ B := IsScalarTower.of_algebraMap_eq' l.comp_algebraMap.symm
  have : IsScalarTower C C₁ B := IsScalarTower.of_algebraMap_eq' q.comp_algebraMap.symm
  have : IsScalarTower R A₁ B := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R A A₁, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq A A₁ B, ← IsScalarTower.algebraMap_eq R A B])
  have : IsScalarTower R C₁ B := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq R C C₁, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq C C₁ B, ← IsScalarTower.algebraMap_eq R C B])
  -- Extend the lifted point once. Restrict it along both sides of the chart square.
  let U := Algebra.algebraMapSubmonoid A₁ (Submonoid.powers g)
  have : IsLocalization U B :=
    AffineDilatation.chart_map_isLocalization J a (Submonoid.powers g) Ag l
  have units : ∀ t : U, IsUnit (φ'.toRingHom t) := by
    rintro ⟨_, x, ⟨m, rfl⟩, rfl⟩
    change IsUnit (φ' (algebraMap A A₁ (g ^ m)))
    rw [hφ', map_pow]
    exact (IsLocalRing.notMem_maximalIdeal.mp hg).pow m
  let point : B →+* R' := IsLocalization.lift (M := U) units
  let : Algebra B R' := point.toAlgebra
  let : Algebra Ag R' := (point.comp (algebraMap Ag B)).toAlgebra
  let : Algebra C R' := (point.comp (algebraMap C B)).toAlgebra
  let : Algebra C₁ R' := (point.comp q.toRingHom).toAlgebra
  let : Algebra A R' := φ.toRingHom.toAlgebra
  let : Algebra A₁ R' := φ'.toRingHom.toAlgebra
  have : IsScalarTower C₁ B R' := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower C C₁ R' := IsScalarTower.of_algebraMap_eq' (by
    change point.comp (algebraMap C B) =
      (point.comp (algebraMap C₁ B)).comp (algebraMap C C₁)
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq C C₁ B])
  have : IsScalarTower C Ag R' := IsScalarTower.of_algebraMap_eq' (by
    change point.comp (algebraMap C B) = (point.comp (algebraMap Ag B)).comp _
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq C Ag B])
  have lift (x : A₁) : point (algebraMap A₁ B x) = φ' x := IsLocalization.lift_eq units x
  have : IsScalarTower A₁ B R' := IsScalarTower.of_algebraMap_eq'
    (RingHom.ext fun x => (lift x).symm)
  have base (x : A) : point (algebraMap A B x) = φ x := by
    rw [IsScalarTower.algebraMap_apply A A₁ B, lift]
    exact hφ' x
  have : IsScalarTower A Ag R' := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun x => by
    change φ x = point (algebraMap Ag B (algebraMap A Ag x))
    rw [← IsScalarTower.algebraMap_apply A Ag B, base])
  have : Algebra.FormallyEtale A Ag := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
  have : Algebra.FormallyEtale A₁ B := Algebra.FormallyEtale.of_isLocalization U
  have irr : Irreducible (algebraMap R R' π) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hR'.map_maximalIdeal, hπ,
      Ideal.map_span, Set.image_singleton]
  rw [smoothnessDefect_Spec_eq, smoothnessDefect_Spec_eq,
    ← length_after_etale R A Ag R', ← length_after_etale R A₁ B R']
  have regular : IsSMulRegular B (algebraMap R Ag π) := by
    rw [IsScalarTower.algebraMap_apply R A Ag]
    exact (AffineDilatation.isSMulRegular_and_map_eq_span_singleton
      (J.map (algebraMap A Ag)) (algebraMap A Ag a) (Ideal.mem_map_of_mem _ hπJ)).1
  refine length_decrease_on_chart (A := Ag) (B := B) π hπ _ irr hθ y z b hby hbz
    quadratic regular ?_ kernel onto
  rw [IsScalarTower.algebraMap_apply C₁ B R', ← IsScalarTower.algebraMap_apply R C₁ B,
    IsScalarTower.algebraMap_apply R A B]
  exact (base a).trans (φ.commutes π)

end JacobiLength

end

open JacobiLength in
theorem
  _root_.NeronModelInfra.smoothnessDefect_affineDilatation_add_one_le_of_isSmoothAt_of_mem_freeLocus
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (π : R) (hπ : IsLocalRing.maximalIdeal R = Ideal.span {π})
    {A : Type u} [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (J : Ideal A) (hπJ : algebraMap R A π ∈ J)
    [Algebra (IsLocalRing.ResidueField R) (A ⧸ J)] [IsScalarTower R (IsLocalRing.ResidueField R)
      (A ⧸ J)]
    (hN : ∀ g : A,
      (∀ (R'' : Type u) [CommRing R''] [IsDomain R''] [IsDiscreteValuationRing R''] [Algebra R R'']
        [IsLocalHom (algebraMap R R'')], IsIndexOneExtension R R'' →
        ∀ c : A →ₐ[R] R'', J ≤ (IsLocalRing.maximalIdeal R'').comap c →
          g ∈ (IsLocalRing.maximalIdeal R'').comap c) → g ∈ J)
    (R' : Type u) [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] (hR' : IsIndexOneExtension R R')
    (φ : A →ₐ[R] R')
    (𝔮 : Ideal (A ⧸ J)) [𝔮.IsPrime] (h𝔮 : 𝔮.comap (Ideal.Quotient.mk J) =
      (IsLocalRing.maximalIdeal R').comap φ)
    (hsmooth : Algebra.IsSmoothAt (IsLocalRing.ResidueField R) 𝔮)
    (hfree : (⟨𝔮, ‹_›⟩ : PrimeSpectrum (A ⧸ J)) ∈
      Module.freeLocus (A ⧸ J) ((A ⧸ J) ⊗[A] Ω[A⁄R]))
    (φ' : AffineDilatation.Ring J (algebraMap R A π) →ₐ[R] R')
    (hφ' : ∀ a : A, φ' (algebraMap A (AffineDilatation.Ring J (algebraMap R A π)) a) = φ a) :
    smoothnessDefect
        (Spec.map (CommRingCat.ofHom (algebraMap R (AffineDilatation.Ring J (algebraMap R A π)))))
        (Spec.map (CommRingCat.ofHom φ'.toRingHom)) + 1 ≤
      max 1 (smoothnessDefect (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom φ.toRingHom)))  := by
  classical
  let 𝔭 : Ideal A := (IsLocalRing.maximalIdeal R').comap φ.toRingHom
  have : 𝔭.IsPrime := Ideal.comap_isPrime _ _
  have h𝔮' : 𝔮.comap (Ideal.Quotient.mk J) = 𝔭 := h𝔮
  obtain ⟨g, hg, r, n, C, iC, iRC, iCAg, iT, hCsm, hθ, y, z, b, hby, hbz, hJC, hlin⟩ :=
    Algebra.exists_smooth_surjective_localizationAway_basis_kaehlerDifferential_comap_eq_span
      π hπ J hπJ 𝔭 𝔮 h𝔮' hsmooth hfree
  let : CommRing C := iC
  let : Algebra R C := iRC
  let : Algebra C (Localization.Away g) := iCAg
  have : IsScalarTower R C (Localization.Away g) := iT
  let Ag := Localization.Away g
  let I := Ideal.span (insert (algebraMap R C π) (Set.range z))
  have into : RingHom.ker (algebraMap C Ag) ≤ I := by
    unfold I
    rw [← hJC]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  have quadratic := le_sq_of_linearIndependent_tmul_D_of_forall_indexOne π hπ hθ z into
    hlin (center_comap_saturated g J I hJC hN)
  exact defect_decrease_on_chart π hπ J hπJ R' hR' φ φ' hφ' g hg hθ y z b hby hbz hJC quadratic

end NeronModelInfra.Dilatations.DefectDecrease
end
