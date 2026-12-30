/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RegularLocalRing.Defs
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.AnyDimension
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.UnramifiedCodimensionOne
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UnramifiedLocusBaseChange
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Basic
public import Nyll.SchemeTheory.Affine.StalkLocalization
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.Sober

/-!
# Pointwise purity for quasi-finite morphisms

The flat criterion (0BJH) and normal-source criterion (0BMB) use the
same reduction to a finite-type neighborhood. The affine comparisons
below also apply to individual charts without global purity hypotheses.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- Etaleness at an affine prime gives an actual etale open in the original scheme. -/
theorem exists_etale_open_of_isEtaleAt_appLE
    {X Y : Scheme.{u}} (f : X ⟶ Y) {x : X}
    (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hx : x ∈ V)
    (hfp : (f.appLE U V hVU).hom.FinitePresentation)
    (hetale :
      let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
      Algebra.IsEtaleAt Γ(Y, U) (hV.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let : Algebra R S := (f.appLE U V hVU).hom.toAlgebra
  let : Algebra.FinitePresentation R S := hfp
  let q := hV.primeIdealOf ⟨x, hx⟩
  let : Algebra.IsEtaleAt R q.asIdeal := hetale
  obtain ⟨a, haq, ha⟩ := Algebra.exists_etale_of_isEtaleAt (R := R) q.asIdeal
  let L := Localization.Away a
  let : Algebra.Etale R L := ha
  let i : Spec (CommRingCat.of L) ⟶ Spec S :=
    Spec.map (CommRingCat.ofHom (algebraMap S L))
  let j : Spec (CommRingCat.of L) ⟶ X := i ≫ hV.fromSpec
  let g : Spec (CommRingCat.of L) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (algebraMap R L))
  let : Etale g := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr ha)
  have hmap : f.appLE U V hVU ≫ CommRingCat.ofHom (algebraMap S L) =
      CommRingCat.ofHom (algebraMap R L) := by
    apply CommRingCat.hom_ext
    exact (IsScalarTower.algebraMap_eq R S L).symm
  have hj : j ≫ f = g ≫ hU.fromSpec := by
    dsimp only [j, g, i]
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hVU,
      ← Category.assoc, ← Spec.map_comp, hmap]
  let : Etale (j ≫ f) := by rw [hj]; infer_instance
  have hxj : x ∈ j.opensRange := by
    have hq : q ∈ Set.range (PrimeSpectrum.comap (algebraMap S L)) := by
      rw [PrimeSpectrum.localization_away_comap_range L a]
      exact haq
    obtain ⟨z, hz⟩ := hq
    refine ⟨z, ?_⟩
    change hV.fromSpec (i z) = x
    rw [show i z = q from hz]
    exact hV.fromSpec_primeIdealOf ⟨x, hx⟩
  refine ⟨j.opensRange, hxj, ?_⟩
  have h : Etale (j.isoOpensRange.inv ≫ (j ≫ f)) := inferInstance
  rw [← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp] at h
  exact h

/-- Codimension-one unramified stalk maps at the generalizations of a
point give the original height-one prime condition in every affine chart. -/
theorem isUnramifiedAt_height_one_appLE_of_specializations
    {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X)
    (U : Y.Opens) (hU : IsAffineOpen U) (V : X.Opens) (hV : IsAffineOpen V)
    (hVU : V ≤ f ⁻¹ᵁ U) (hxV : x ∈ V)
    (hunramified : ∀ x' : X, x' ⤳ x → ringKrullDim (X.presheaf.stalk x') = 1 →
      (f.stalkMap x').hom.FormallyUnramified) :
    let : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
    ∀ (q' : Ideal Γ(X, V)) [q'.IsPrime],
      q' ≤ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal → q'.height = 1 →
        Algebra.IsUnramifiedAt Γ(Y, U) q' := by
  intro alg
  let R := Γ(Y, U)
  let S := Γ(X, V)
  let q := hV.primeIdealOf ⟨x, hxV⟩
  intro q' _ hq'q hq'height
  let y : V := hV.isoSpec.inv (⟨q', inferInstance⟩ : PrimeSpectrum S)
  have hy : hV.primeIdealOf y = (⟨q', inferInstance⟩ : PrimeSpectrum S) :=
    Scheme.inv_hom_apply hV.isoSpec _
  have hyx : (y : X) ⤳ x := by
    have hspecial : (⟨q', inferInstance⟩ : PrimeSpectrum S) ⤳ q :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hq'q
    have hmap := hspecial.map hV.fromSpec.continuous
    rw [← hy, hV.fromSpec_primeIdealOf y,
      hV.fromSpec_primeIdealOf ⟨x, hxV⟩] at hmap
    exact hmap
  have hydim : ringKrullDim (X.presheaf.stalk (y : X)) = 1 := by
    let : Algebra S (X.presheaf.stalk (y : X)) := X.presheaf.algebra_section_stalk y
    let : IsLocalization.AtPrime (X.presheaf.stalk (y : X))
        (hV.primeIdealOf y).asIdeal := hV.isLocalization_stalk y
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hV.primeIdealOf y).asIdeal
      (X.presheaf.stalk (y : X)), hy, hq'height]
    rfl
  have hlocal := (formallyUnramified_stalkMap_iff U hU V hV hVU y.property).mp
    (hunramified y hyx hydim)
  change Algebra.IsUnramifiedAt R (hV.primeIdealOf y).asIdeal at hlocal
  rw [hy] at hlocal
  exact hlocal

/-- Restrict the codimension-one hypothesis to the finite-type neighborhood. -/
private theorem unramifiedAt_in_open
    {X Y : Scheme.{u}} (f : X ⟶ Y) (T : X.Opens) [LocallyOfFiniteType (T.ι ≫ f)]
    (t : T.toScheme)
    (h : ∀ y : X, y ⤳ T.ι t → ringKrullDim (X.presheaf.stalk y) = 1 →
      (f.stalkMap y).hom.FormallyUnramified)
    (z : T.toScheme) (hz : z ⤳ t) (hd : ringKrullDim (T.toScheme.presheaf.stalk z) = 1) :
    UnramifiedAt (T.ι ≫ f) z := by
  rw [IsOpenImmersion.ringKrullDim_stalk_eq T.ι z] at hd
  rw [unramifiedAt_iff_formallyUnramified_stalkMap, Scheme.Hom.stalkMap_comp T.ι f z]
  exact (h (T.ι z) (hz.map T.ι.continuous) hd).comp (FormallyUnramified.stalkMap T.ι z)

private theorem etale_open_of_restriction
    {X Y : Scheme.{u}} (f : X ⟶ Y) (T : X.Opens) (t : T.toScheme)
    (h : EtaleAt (T.ι ≫ f) t) :
    ∃ W : X.Opens, T.ι t ∈ W ∧ Etale (W.ι ≫ f) := by
  obtain ⟨W, _, mem, et⟩ := exists_isAffineOpen_etale_comp_ι_of_etaleAt f (T.ι t)
    (etaleAt_of_open_precomp T.ι f t h)
  exact ⟨W, mem, et⟩

/-- Stacks Project, Tag 0BJH. A flat map between locally Noetherian schemes
is etale on a neighborhood of a quasi-finite point which is not generic,
provided the original stalk maps are unramified at all codimension-one
generalizations. The finite-type assumption is imposed only near that point,
as in the usual definition of being quasi-finite at a point. -/
theorem exists_etale_open_of_flat_of_quasiFiniteAt_of_unramified_codimensionOne
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] (x : X)
    (hfiniteType : ∃ T : X.Opens, x ∈ T ∧ LocallyOfFiniteType (T.ι ≫ f))
    (hquasi : f.QuasiFiniteAt x) (hnotgeneric : x ∉ genericPoints X)
    (hunramified : ∀ x' : X, x' ⤳ x → ringKrullDim (X.presheaf.stalk x') = 1 →
      (f.stalkMap x').hom.FormallyUnramified) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  obtain ⟨T, hx, ht⟩ := hfiniteType
  let t : T.toScheme := ⟨x, hx⟩
  apply etale_open_of_restriction f T t
  apply etaleAt_of_flat_of_unramifiedAt_codimensionOne (T.ι ≫ f) t
  · exact ⟨finiteTypeAt_of_locallyOfFiniteType _ _,
      Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mpr hquasi⟩
  · intro gen
    have zero := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints T.toScheme t).mpr gen
    rw [IsOpenImmersion.ringKrullDim_stalk_eq T.ι t] at zero
    exact hnotgeneric ((ringKrullDim_stalk_eq_zero_iff_mem_genericPoints X x).mp zero)
  · exact unramifiedAt_in_open f T t hunramified

/-- Positive local dimension suffices for the pointwise flat purity criterion. -/
theorem exists_etale_open_of_flat_of_quasiFiniteAt_of_positive_dimension
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] (x : X)
    (hquasi : f.QuasiFiniteAt x)
    (hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hunramified : ∀ x' : X, x' ⤳ x → ringKrullDim (X.presheaf.stalk x') = 1 →
      (f.stalkMap x').hom.FormallyUnramified) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  refine exists_etale_open_of_flat_of_quasiFiniteAt_of_unramified_codimensionOne f x
    ⟨⊤, trivial, inferInstance⟩ hquasi ?_ hunramified
  intro hx
  rw [(ringKrullDim_stalk_eq_zero_iff_mem_genericPoints X x).mpr hx] at hdim
  norm_num at hdim

/-- Stacks Project, Tag 0BMB: purity of the branch locus at the original
point. Normality and regularity are only required at the two specified
stalks; their equal positive dimensions and the original codimension-one
unramifiedness construct an actual etale open neighborhood. -/
theorem exists_etale_open_of_normal_of_regular_of_quasiFiniteAt_of_unramified_codimensionOne
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (x : X)
    [IsDomain (X.presheaf.stalk x)] [IsIntegrallyClosed (X.presheaf.stalk x)]
    [IsRegularLocalRing (Y.presheaf.stalk (f x))]
    (hfiniteType : ∃ T : X.Opens, x ∈ T ∧ LocallyOfFiniteType (T.ι ≫ f))
    (hquasi : f.QuasiFiniteAt x)
    (hdim : ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (f x)))
    (hpositive : (1 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x))
    (hunramified : ∀ x' : X, x' ⤳ x → ringKrullDim (X.presheaf.stalk x') = 1 →
      (f.stalkMap x').hom.FormallyUnramified) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  obtain ⟨T, hx, ht⟩ := hfiniteType
  let t : T.toScheme := ⟨x, hx⟩
  let e : X.presheaf.stalk x ≃+* T.toScheme.presheaf.stalk t :=
    (asIso (T.ι.stalkMap t)).commRingCatIsoToRingEquiv
  have : IsDomain (T.toScheme.presheaf.stalk t) :=
    MulEquiv.isDomain (X.presheaf.stalk x) e.symm.toMulEquiv
  have : IsIntegrallyClosed (T.toScheme.presheaf.stalk t) := IsIntegrallyClosed.of_equiv e
  apply etale_open_of_restriction f T t
  refine etaleAt_of_quasiFiniteAt_of_unramifiedAt_codimensionOne (T.ι ≫ f) t
    (IsNormalRing.of_isIntegrallyClosed _) (inferInstance : IsRegularLocalRing
      (Y.presheaf.stalk (f x))) ⟨finiteTypeAt_of_locallyOfFiniteType _ _,
        Scheme.Hom.quasiFiniteAt_comp_iff_of_isOpenImmersion.mpr hquasi⟩ ?_ ?_
    (unramifiedAt_in_open f T t hunramified)
  · exact (IsOpenImmersion.ringKrullDim_stalk_eq T.ι t).trans hdim
  · exact hpositive.trans (IsOpenImmersion.ringKrullDim_stalk_eq T.ι t).symm.le

end AlgebraicGeometry
