/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackCompHomAppCompPullbackUnitIsoHom
public import Nyll.SchemeTheory.Modules.Functoriality.UniqueIsoPullbackMapIsoEq
public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsUnitTransitionTransitionFaceMulEq

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.TransitionEqMulMul

/-! # Gluing frames with identity transitions

Retain the chart index on each smaller open. Intersections remain
subordinate to the first chart, so the gluing basis comes with its
frames without making any local choices.
-/

public section

open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme.Modules.CechTrivialisation

variable {Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {M : Y.Modules}
  (τ : CechTrivialisation 𝒱 M)

theorem agree_on_overlap (h : ∀ s : 𝒱.Idx 1, τ.transition s = 1)
    {a b : 𝒱.ι} {W : Y.Opens} (ha : W ≤ 𝒱.U a) (hb : W ≤ 𝒱.U b) :
    τ.restrict ha = τ.restrict hb := by
  suffices agree : ∀ i j : 𝒱.ι, i < j → ∀ (hi : W ≤ 𝒱.U i) (hj : W ≤ 𝒱.U j),
      τ.restrict hi = τ.restrict hj by
    rcases lt_trichotomy a b with lt | rfl | gt
    · exact agree _ _ lt ha hb
    · rfl
    · exact (agree _ _ gt hb ha).symm
  intro i j lt hi hj
  let edge : 𝒱.Idx 1 := ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr (fun k => by
    fin_cases k
    exact lt)⟩
  have sub : W ≤ 𝒱.inter edge := le_iInf fun k => by
    fin_cases k
    · exact hi
    · exact hj
  have scalar := τ.transitionSection_restrict sub _ _ (𝒱.inter_le edge 0) (𝒱.inter_le edge 1)
  rw [← transition_eq_transitionSection, h, map_one] at scalar
  have eq : (τ.restrict hi).symm ≪≫ τ.restrict hj = Iso.refl _ :=
    unitAutSection_injective W (scalar.symm.trans (unitAutSection_refl W).symm)
  exact ((Iso.symm_self_id_assoc (τ.restrict hi).symm (τ.restrict hj)).symm.trans
    ((congrArg (Iso.trans (τ.restrict hi)) eq).trans (Iso.trans_refl _))).symm

theorem unit_square {V W : Y.Opens} (h : W ≤ V) :
    (pullback (Y.homOfLE h)).mapIso (pullbackUnitIso V.ι) ≪≫ pullbackUnitIso (Y.homOfLE h) =
      restrictPullbackIsoOfLE (SheafOfModules.unit Y.ringCatSheaf) h ≪≫ pullbackUnitIso W.ι := by
  apply Iso.ext
  unfold restrictPullbackIsoOfLE
  erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.app_hom, Category.assoc]
  erw [TrivialisationTransport.congr_unit]
  exact (pullbackComp_hom_app_comp_pullbackUnitIso_hom (Y.homOfLE h) V.ι).symm

private theorem descent_square {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {A B U : C} {A' B' U' : D} (p : F.obj A ≅ A') (q : F.obj B ≅ B') (e : F.obj U ≅ U')
    (a : A ≅ U) (b : B ≅ U) (a' : A' ≅ U') (b' : B' ≅ U')
    (ha : a' = p.symm ≪≫ F.mapIso a ≪≫ e) (hb : F.mapIso b ≪≫ e = q ≪≫ b') :
    F.mapIso (a ≪≫ b.symm) = p ≪≫ (a' ≪≫ b'.symm) ≪≫ q.symm := by
  have inv : b'.symm ≪≫ q.symm = e.symm ≪≫ (F.mapIso b).symm := congrArg Iso.symm hb.symm
  simp only [ha, Functor.mapIso_trans, Functor.mapIso_symm, Iso.trans_assoc,
    Iso.self_symm_id_assoc, inv]

theorem nonempty_iso_unit_of_forall_transition_eq_one
    (h : ∀ s : 𝒱.Idx 1, τ.transition s = 1) :
    Nonempty (M ≅ SheafOfModules.unit Y.ringCatSheaf) := by
  let I := Σ a : 𝒱.ι, Set.Iic (𝒱.U a)
  let U (i : I) : Y.Opens := i.2.val
  have covers : (⨆ i, U i) = ⊤ := by
    rw [eq_top_iff, ← 𝒱.iSup_eq_top]
    exact iSup_le fun a => le_iSup U (⟨a, 𝒱.U a, Set.mem_Iic.mpr le_rfl⟩ : I)
  have basis (i j : I) : U i ⊓ U j ≤ ⨆ k : {k : I // U k ≤ U i ⊓ U j}, U k.val := by
    let k : I := ⟨i.1, U i ⊓ U j, Set.mem_Iic.mpr (inf_le_left.trans i.2.property)⟩
    exact le_iSup_of_le (⟨k, le_rfl⟩ : {k : I // U k ≤ U i ⊓ U j}) le_rfl
  let e (i : I) := τ.restrict (a := i.1) (W := U i) i.2.property ≪≫ (pullbackUnitIso (U i).ι).symm
  obtain ⟨iso, _, _⟩ := existsUnique_iso_forall_pullback_mapIso_eq_of_iSup_eq_top M
    (SheafOfModules.unit Y.ringCatSheaf) U covers basis e (by
      intro i j sub
      exact descent_square (pullback (Y.homOfLE sub)) (restrictPullbackIsoOfLE M sub)
        (restrictPullbackIsoOfLE _ sub) (pullbackUnitIso (Y.homOfLE sub)) _ _ _ _
        ((τ.agree_on_overlap h (a := j.1) (b := i.1) (W := U j) j.2.property
          (sub.trans i.2.property)).trans
          (τ.restrict_trans (a := i.1) i.2.property sub)) (unit_square sub))
  exact ⟨iso⟩

end AlgebraicGeometry.Scheme.Modules.CechTrivialisation
