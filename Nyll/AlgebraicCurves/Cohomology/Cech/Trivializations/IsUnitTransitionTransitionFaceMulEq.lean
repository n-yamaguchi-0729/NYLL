/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackCompHomAppCompPullbackUnitIsoHom
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop

/-! # Comparing local trivializations

The associativity equation for pullback gives a common comparison
on the domain of two local frames. It cancels when their ratio is
formed. Thus only the action on the structure sheaf enters the
restriction of their transition.
-/

public section

open CategoryTheory Opposite
universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y V B : Scheme.{u}}

namespace TrivialisationTransport

variable {T T' A' : Scheme.{u}}

theorem pullbackCongr_inv_app_eq {f g : T ⟶ A'} (e : f = g) (M : A'.Modules) :
    (pullbackCongr e).inv.app M = eqToHom (by rw [e]) := by
  cases e
  rfl

theorem congr_nat {f f' : T' ⟶ T} (e : f = f') {M N : T.Modules} (φ : M ⟶ N) :
    (pullbackCongr e).hom.app M ≫ (pullback f').map φ =
      (pullback f).map φ ≫ (pullbackCongr e).hom.app N :=
  ((pullbackCongr e).hom.naturality φ).symm

theorem congr_unit {f f' : T' ⟶ T} (e : f = f') :
    (pullbackCongr e).hom.app (SheafOfModules.unit T.ringCatSheaf) ≫ (pullbackUnitIso f').hom =
      (pullbackUnitIso f).hom := by
  cases e
  exact Category.id_comp _

theorem pullback_associativity_inv {W : Scheme.{u}} (f : T' ⟶ T) (g : T ⟶ W) (h : W ⟶ A')
  (N : A'.Modules) :
    (pullbackComp f (g ≫ h)).inv.app N ≫ (pullback f).map ((pullbackComp g h).inv.app N) =
      eqToHom (by rw [Category.assoc]) ≫ (pullbackComp (f ≫ g) h).inv.app N ≫
        (pullbackComp f g).inv.app ((pullback h).obj N) := by
  have pentagon := NatTrans.congr_app (pseudofunctor_associativity f g h) N
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, eqToHom_app] at pentagon
  erw [Category.id_comp] at pentagon
  apply (cancel_mono ((pullbackComp f g).hom.app ((pullback h).obj N) ≫
    (pullbackComp (f ≫ g) h).hom.app N)).mp
  simpa only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
    using pentagon

theorem unitAutSection_conj {W W' : Y.Opens} (h : W' ≤ W) (E : StructureAut W) :
    unitAutSection W' ((pullbackUnitIso (Y.homOfLE h)).symm ≪≫
      (pullback (Y.homOfLE h)).mapIso E ≪≫ pullbackUnitIso (Y.homOfLE h)) =
    (Y.presheaf.map (homOfLE h).op).hom (unitAutSection W E) := by
  refine (congrArg W'.topIso.hom.hom
    (pullbackUnitIso_conj_app_top_one_eq_appTop (Y.homOfLE h) E)).trans ?_
  have maps {U V V' Z : Y.Opens} (a : V ⟶ U) (b : Z ⟶ V) (c : V' ⟶ U) (d : Z ⟶ V')
      (x : Γ(Y, U)) :
      (Y.presheaf.map a.op ≫ Y.presheaf.map b.op).hom x =
        (Y.presheaf.map c.op ≫ Y.presheaf.map d.op).hom x := by
    rw [← Functor.map_comp, ← Functor.map_comp, Subsingleton.elim (a.op ≫ b.op) (c.op ≫ d.op)]
  simp only [unitAutSection_eq, Scheme.Hom.appTop, Scheme.homOfLE_app, Scheme.Opens.topIso_hom]
  exact maps _ _ _ _ _

theorem ratio_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {M I : C} {N U : D} (p : N ≅ F.obj M) (q : F.obj I ≅ U) (a b : M ≅ I) :
    (p ≪≫ F.mapIso a ≪≫ q).symm ≪≫ (p ≪≫ F.mapIso b ≪≫ q) =
      q.symm ≪≫ F.mapIso (a.symm ≪≫ b) ≪≫ q := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]

theorem symm_trans_trans_symm_trans {C : Type*} [Category C] {M I : C} (a b c : M ≅ I) :
    (a.symm ≪≫ b) ≪≫ (b.symm ≪≫ c) = a.symm ≪≫ c := by
  rw [Iso.trans_assoc, ← Iso.trans_assoc b, Iso.self_symm_id, Iso.refl_trans]

end TrivialisationTransport

open TrivialisationTransport

private theorem map_three {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B E G : C} {H : D} (a : A ⟶ B) (b : B ⟶ E) (c : E ⟶ G) (d : F.obj G ⟶ H) :
    F.map (a ≫ b ≫ c) ≫ d = F.map a ≫ F.map b ≫ F.map c ≫ d := by
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc]

private theorem restrict_comp_hom (𝓜 : Y.Modules) (ι : V ⟶ Y) (k : B ⟶ V)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ (SheafOfModules.unit V.ringCatSheaf : V.Modules))
    {B' : Scheme.{u}} (q : B' ⟶ B) (e'' : (q ≫ k) ≫ ι = q ≫ k ≫ ι) :
    (pullbackCongr e'').inv.app 𝓜 ≫ (pullbackComp (q ≫ k) ι).inv.app 𝓜 ≫
      (pullback (q ≫ k)).map τ.hom ≫ (pullbackUnitIso (q ≫ k)).hom =
    (pullbackComp q (k ≫ ι)).inv.app 𝓜 ≫
      (pullback q).map ((pullbackComp k ι).inv.app 𝓜 ≫
        (pullback k).map τ.hom ≫ (pullbackUnitIso k).hom) ≫ (pullbackUnitIso q).hom := by
  have natural := ((pullbackComp q k).inv.naturality τ.hom).symm
  erw [map_three (pullback q) ((pullbackComp k ι).inv.app 𝓜)
    ((pullback k).map τ.hom) (pullbackUnitIso k).hom (pullbackUnitIso q).hom]
  have assoc := pullback_associativity_inv q k ι 𝓜
  erw [reassoc_of% assoc]
  erw [reassoc_of% natural]
  have unit := pullbackComp_hom_app_comp_pullbackUnitIso_hom q k
  have cancel := congrArg ((pullbackComp q k).inv.app (SheafOfModules.unit V.ringCatSheaf) ≫ ·) unit
  erw [Iso.inv_hom_id_app_assoc (pullbackComp q k)] at cancel
  erw [← cancel, pullbackCongr_inv_app_eq]

theorem restrictTrivialisation_comp (𝓜 : Y.Modules)
   (ι : V ⟶ Y) (j : B ⟶ Y) (k : B ⟶ V) (e : k ≫ ι = j)
    (τ : (Scheme.Modules.pullback ι).obj 𝓜 ≅ (SheafOfModules.unit V.ringCatSheaf : V.Modules))
    {B' : Scheme.{u}} (q : B' ⟶ B) (j' : B' ⟶ Y) (e' : q ≫ j = j') (k' : B' ⟶ V) (Hk : q ≫ k = k')
    (e'' : k' ≫ ι = j') :
    restrictTrivialisation 𝓜 ι j' k' e'' τ =
      ((pullbackComp q j).app 𝓜 ≪≫ (pullbackCongr e').app 𝓜).symm ≪≫
        (Scheme.Modules.pullback q).mapIso (restrictTrivialisation 𝓜 ι j k e τ) ≪≫
          pullbackUnitIso q := by
  subst e e' Hk
  apply Iso.ext
  exact restrict_comp_hom 𝓜 ι k τ q e''

namespace CechTrivialisation

variable {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules} (τ : CechTrivialisation 𝒱 𝓜)

theorem restrict_trans
   {a : 𝒱.ι} {W W' : Y.Opens} (h : W ≤ 𝒱.U a) (h' : W' ≤ W) :
    τ.restrict (h'.trans h) =
      (restrictPullbackIsoOfLE 𝓜 h').symm ≪≫
        (Scheme.Modules.pullback (Y.homOfLE h')).mapIso (τ.restrict h) ≪≫ pullbackUnitIso
          (Y.homOfLE h') :=
  restrictTrivialisation_comp 𝓜 _ _ _ (Y.homOfLE_ι h) (τ a) _ _ (Y.homOfLE_ι h') _
    (Y.homOfLE_homOfLE h' h) (Y.homOfLE_ι (h'.trans h))

theorem transition_eq_transitionSection
   (s : 𝒱.Idx 1) :
    τ.transition s = transitionSection τ (𝒱.inter s) (s.val 0) (s.val 1) (𝒱.inter_le s 0)
      (𝒱.inter_le s 1) := rfl

theorem transitionSection_restrict
   {W W' : Y.Opens} (h' : W' ≤ W) (a b : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) :
    (Y.presheaf.map (homOfLE h').op).hom (transitionSection τ W a b ha hb) = transitionSection
      τ W' a b (h'.trans ha) (h'.trans
      hb) := by
  unfold transitionSection
  refine (unitAutSection_conj h' _).symm.trans ?_
  apply congrArg (unitAutSection W')
  rw [restrict_trans τ ha h', restrict_trans τ hb h']
  exact (ratio_map _ _ _ _ _).symm

theorem transitionSection_mul
   (W : Y.Opens) (a b c : 𝒱.ι) (ha : W ≤ 𝒱.U a) (hb hb' : W ≤ 𝒱.U b) (hc : W ≤ 𝒱.U c) :
    transitionSection τ W a b ha hb * transitionSection τ W b c hb' hc =
      transitionSection τ W a c ha hc := by
  unfold transitionSection
  erw [← unitAutSection_trans, symm_trans_trans_symm_trans]

theorem isUnit_transition
   (s : 𝒱.Idx 1) : IsUnit (τ.transition s) :=
  isUnit_unitAutSection _ ((τ.restrict (𝒱.inter_le s 0)).symm ≪≫ τ.restrict (𝒱.inter_le s 1))

theorem transition_face_mul_eq
   (r : 𝒱.Idx 2) :
    (Y.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒱.U r.val 2)).op).hom
        (τ.transition (𝒱.face r 2)) *
        (Y.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒱.U r.val 0)).op).hom
        (τ.transition (𝒱.face r 0)) =
      (Y.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒱.U r.val 1)).op).hom
        (τ.transition (𝒱.face r 1))
        := by
  simp only [transition_eq_transitionSection]
  erw [transitionSection_restrict, transitionSection_restrict, transitionSection_restrict]
  exact τ.transitionSection_mul (𝒱.inter r) (r.val 0) (r.val 1) (r.val 2) _ _ _ _

theorem isUnit_transition_and_transition_face_mul_eq
    {Y : Scheme.{u}} (𝒱 : Y.OrderedAffineCover) (𝓜 : Y.Modules)
    (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜) :
    (∀ s : 𝒱.Idx 1, IsUnit (τ.transition s)) ∧
    ∀ r : 𝒱.Idx 2,
      (Y.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒱.U r.val 2)).op).hom (τ.transition
        (𝒱.face r 2)) *
          (Y.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒱.U r.val 0)).op).hom (τ.transition
            (𝒱.face r
            0)) =
        (Y.presheaf.map (homOfLE (CechCochains.inter_le_omit 𝒱.U r.val 1)).op).hom (τ.transition
          (𝒱.face r 1)) :=
  ⟨isUnit_transition τ, transition_face_mul_eq τ⟩

end CechTrivialisation

end AlgebraicGeometry.Scheme.Modules
