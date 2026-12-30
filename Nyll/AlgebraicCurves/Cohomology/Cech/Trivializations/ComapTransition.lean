/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop
public import Mathlib.CategoryTheory.Iso
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackCompHomAppCompPullbackUnitIsoHom

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsUnitTransitionTransitionFaceMulEq

/-! # Pulling back a local frame through any factorization

Choose a chart through which an open maps. Restricting the resulting
frame only changes the source of the factorization. On a common open
the two frame comparisons cancel, leaving the pullback of their ratio.
-/

@[expose] public noncomputable section

open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme.Modules
namespace TrivialisationTransport

variable {X Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {M : Y.Modules}
    (τ : CechTrivialisation 𝒱 M) (h : X ⟶ Y)

theorem change_source {B V : Scheme.{u}} (q : B ⟶ V) (i : V ⟶ X) (N : Y.Modules) :
    (pullbackComp q i).inv.app ((pullback h).obj N) ≫
      (pullback q).map ((pullbackComp i h).hom.app N) =
      (pullbackComp (q ≫ i) h).hom.app N ≫
      eqToHom (by rw [Category.assoc]) ≫ (pullbackComp q (i ≫ h)).inv.app N := by
  have assoc := pullback_associativity_inv q i h N
  let e : (pullback (q ≫ i ≫ h)).obj N ⟶ (pullback ((q ≫ i) ≫ h)).obj N :=
    eqToHom (by rw [Category.assoc])
  apply (cancel_epi (e ≫ (pullbackComp (q ≫ i) h).inv.app N)).mp
  dsimp only [e]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  erw [← reassoc_of% assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id]

theorem restrictTrivialisation_pullback (N : Y.Modules)
    {A V B : Scheme.{u}} (ι : A ⟶ Y) (i : V ⟶ X) (k : V ⟶ A) (ek : k ≫ ι = i ≫ h)
    (t : (pullback ι).obj N ≅ SheafOfModules.unit A.ringCatSheaf)
    (j : B ⟶ X) (q : B ⟶ V) (eq : q ≫ i = j) (e : (q ≫ k) ≫ ι = j ≫ h) :
    restrictTrivialisation ((pullback h).obj N) i j q eq
      ((pullbackComp i h).app N ≪≫ restrictTrivialisation N ι (i ≫ h) k ek t) =
    (pullbackComp j h).app N ≪≫ restrictTrivialisation N ι (j ≫ h) (q ≫ k) e t := by
  subst j
  rw [restrictTrivialisation_comp N ι (i ≫ h) k ek t q ((q ≫ i) ≫ h)
    (Category.assoc q i h).symm _ rfl e]
  apply Iso.ext
  have move := change_source h q i N
  let r := (restrictTrivialisation N ι (i ≫ h) k ek t).hom
  let u := (pullbackUnitIso q).hom
  change (𝟙 _ ≫ (pullbackComp q i).inv.app ((pullback h).obj N) ≫
      (pullback q).map ((pullbackComp i h).hom.app N ≫ r) ≫ u) =
    (pullbackComp (q ≫ i) h).hom.app N ≫
      ((pullbackCongr (Category.assoc q i h).symm).inv.app N ≫
        (pullbackComp q (i ≫ h)).inv.app N) ≫ (pullback q).map r ≫ u
  rw [Category.id_comp]
  have mapped := (pullback q).map_comp ((pullbackComp i h).hom.app N) r
  refine (congrArg (fun g => (pullbackComp q i).inv.app ((pullback h).obj N) ≫ g ≫ u)
    mapped).trans ?_
  have combine {A B₀ C D E F : B.Modules} (a : A ⟶ B₀) (b : B₀ ⟶ C) (c : C ⟶ D)
      (d : D ⟶ E) (f : A ⟶ F) (g : F ⟶ C) (h : a ≫ b = f ≫ g) :
      a ≫ (b ≫ c) ≫ d = f ≫ g ≫ c ≫ d := by
    rw [Category.assoc, ← Category.assoc a, h, Category.assoc]
  refine (combine _ _ _ _ _ _ move).trans ?_
  refine (congrArg (fun g => (pullbackComp (q ≫ i) h).hom.app N ≫ g)
    (Category.assoc _ _ _).symm).trans ?_
  exact congrArg (fun g => (pullbackComp (q ≫ i) h).hom.app N ≫
    (g ≫ (pullbackComp q (i ≫ h)).inv.app N) ≫ (pullback q).map r ≫ u)
    (pullbackCongr_inv_app_eq (Category.assoc q i h).symm N).symm

/-- The pulled-back frame on a chart in the source. -/
def chart (a : 𝒱.ι) {U : X.Opens} (ha : U ≤ h ⁻¹ᵁ 𝒱.U a) :
    (pullback U.ι).obj ((pullback h).obj M) ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  (pullbackComp U.ι h).app M ≪≫ restrictTrivialisation M _ _
    (h.resLE _ _ ha) (h.resLE_comp_ι ha) (τ a)

theorem chart_restrict (a : 𝒱.ι) {U W : X.Opens} (ha : U ≤ h ⁻¹ᵁ 𝒱.U a) (le : W ≤ U) :
    restrictTrivialisation ((pullback h).obj M) U.ι W.ι (X.homOfLE le)
      (X.homOfLE_ι le) (chart τ h a ha) = chart τ h a (le.trans ha) := by
  have e : (X.homOfLE le ≫ h.resLE _ _ ha) ≫ (𝒱.U a).ι = W.ι ≫ h := by
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have same : X.homOfLE le ≫ h.resLE _ _ ha = h.resLE _ _ (le.trans ha) :=
    (cancel_mono (𝒱.U a).ι).mp (e.trans (h.resLE_comp_ι (le.trans ha)).symm)
  unfold chart
  refine (restrictTrivialisation_pullback h M _ _ _ (h.resLE_comp_ι ha) (τ a)
    _ _ (X.homOfLE_ι le) e).trans ?_
  have independent {k l : W.toScheme ⟶ (𝒱.U a).toScheme} (p : k = l)
      (ek : k ≫ (𝒱.U a).ι = W.ι ≫ h) (el : l ≫ (𝒱.U a).ι = W.ι ≫ h) :
      restrictTrivialisation M _ _ k ek (τ a) = restrictTrivialisation M _ _ l el (τ a) := by
    cases p
    rfl
  rw [independent same e (h.resLE_comp_ι (le.trans ha))]

/-- Comparison between restricting a pullback and pulling back a restriction. -/
def comparison (N : Y.Modules) {U : Y.Opens} {W : X.Opens} (c : W ≤ h ⁻¹ᵁ U) :
    (pullback W.ι).obj ((pullback h).obj N) ≅
      (pullback (h.resLE _ _ c)).obj ((pullback U.ι).obj N) :=
  (pullbackComp W.ι h).app N ≪≫
    ((pullbackComp (h.resLE _ _ c) U.ι).app N ≪≫ (pullbackCongr (h.resLE_comp_ι c)).app N).symm

theorem chart_factor {U : Y.Opens} {W : X.Opens} (c : W ≤ h ⁻¹ᵁ U) (a : 𝒱.ι)
    (ha : U ≤ 𝒱.U a) (i : W ≤ h ⁻¹ᵁ 𝒱.U a) :
    chart τ h a i = comparison h M c ≪≫
      (pullback (h.resLE _ _ c)).mapIso (τ.restrict ha) ≪≫ pullbackUnitIso (h.resLE _ _ c) := by
  have e : h.resLE _ _ c ≫ Y.homOfLE ha = h.resLE _ _ i := by
    apply (cancel_mono (𝒱.U a).ι).mp
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι]
  unfold chart comparison
  rw [restrictTrivialisation_comp M _ _ _ (Y.homOfLE_ι ha) (τ a)
    _ _ (h.resLE_comp_ι c) _ e (h.resLE_comp_ι i)]
  exact (Iso.trans_assoc _ _ _).symm

theorem ratio_resLE {U : Y.Opens} {W : X.Opens} (c : W ≤ h ⁻¹ᵁ U) (E : StructureAut U) :
    unitAutSection W ((pullbackUnitIso (h.resLE _ _ c)).symm ≪≫
      (pullback (h.resLE _ _ c)).mapIso E ≪≫ pullbackUnitIso (h.resLE _ _ c)) =
      (X.presheaf.map (homOfLE c).op).hom ((h.app U).hom (unitAutSection U E)) := by
  refine (congrArg W.topIso.hom.hom
    (pullbackUnitIso_conj_app_top_one_eq_appTop (h.resLE _ _ c) E)).trans ?_
  rw [unitAutSection_eq, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
  erw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Category.assoc, Category.assoc,
    W.topIso.inv_hom_id, Category.comp_id]
  rfl

theorem ratio_chart {U : Y.Opens} {W : X.Opens} (c : W ≤ h ⁻¹ᵁ U) (a b : 𝒱.ι)
    (ha : U ≤ 𝒱.U a) (hb : U ≤ 𝒱.U b) (i : W ≤ h ⁻¹ᵁ 𝒱.U a) (j : W ≤ h ⁻¹ᵁ 𝒱.U b) :
    unitAutSection W ((chart τ h a i).symm ≪≫ chart τ h b j) =
      (X.presheaf.map (homOfLE c).op).hom ((h.app U).hom (τ.transitionSection U a b ha hb)) := by
  rw [chart_factor τ h c a ha i, chart_factor τ h c b hb j]
  refine (congrArg (unitAutSection W) (ratio_map (pullback (h.resLE _ _ c))
    (comparison h M c) (pullbackUnitIso _) (τ.restrict ha) (τ.restrict hb))).trans ?_
  exact ratio_resLE h c ((τ.restrict ha).symm ≪≫ τ.restrict hb)

theorem comap_chart [IsAffineHom h] (a : 𝒱.ι) {W : X.Opens} (i : W ≤ (𝒱.preimage h).U a) :
    (τ.comap h).restrict i = chart τ h a i := by
  exact restrictTrivialisation_pullback h M _ _ _ (morphismRestrict_ι h (𝒱.U a))
    (τ a) _ _ (X.homOfLE_ι i) (h.resLE_comp_ι i)

end TrivialisationTransport

open TrivialisationTransport

theorem CechTrivialisation.comap_transition
    {Y Y' : Scheme.{u}} (h : Y' ⟶ Y) [IsAffineHom h] (𝒱 : Y.OrderedAffineCover) (𝓜 : Y.Modules)
    (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) (s : 𝒱.Idx 1) :
    (τ.comap h).transition s =
      (Y'.presheaf.map (homOfLE ((𝒱.preimage_inter h s).le)).op).hom ((h.app (𝒱.inter s)).hom
        (τ.transition s)) :=
  by
    unfold CechTrivialisation.transition CechTrivialisation.transitionSection
    rw [comap_chart, comap_chart]
    exact ratio_chart τ h ((𝒱.preimage_inter h s).le) _ _ (𝒱.inter_le s 0) (𝒱.inter_le s 1) _ _

end AlgebraicGeometry.Scheme.Modules
