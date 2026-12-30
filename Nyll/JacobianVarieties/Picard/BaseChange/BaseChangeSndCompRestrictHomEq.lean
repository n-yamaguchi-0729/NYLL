/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Rigidification.PoincareRigidifiedNormBaseChange
public import Nyll.JacobianVarieties.Picard.Rigidification.PoincareRigidifiedPullbackComposition
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

/-! # Restriction along the second projection after base change -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC

namespace AlgebraicGeometry.RelPicard

namespace ScalarRestriction

variable {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {C T : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (τ : SchemeHomOver (specMap R K) (specMap R K)) (t : T ⟶ Spec (.of K))

/-- Pasting Cartesian squares gives the comparison, even for a noninvertible scalar map. -/
def shiftIso : pullback (baseChange R c K) t ≅ pullback (baseChange R c K) (t ≫ τ.val) :=
  ((IsPullback.of_hasPullback (baseChange R c K) t).paste_horiz
    (isPullback_baseChangeSnd c τ)).isoPullback

theorem shift_fst :
    (shiftIso c τ t).hom ≫ pullback.fst (baseChange R c K) (t ≫ τ.val) =
      pullback.fst (baseChange R c K) t ≫ baseChangeSnd c τ :=
  ((IsPullback.of_hasPullback (baseChange R c K) t).paste_horiz
    (isPullback_baseChangeSnd c τ)).isoPullback_hom_fst

theorem shift_snd :
    (shiftIso c τ t).hom ≫ pullback.snd (baseChange R c K) (t ≫ τ.val) =
      pullback.snd (baseChange R c K) t :=
  ((IsPullback.of_hasPullback (baseChange R c K) t).paste_horiz
    (isPullback_baseChangeSnd c τ)).isoPullback_hom_snd

theorem shift_section (ε : SchemeHomOver (𝟙 _) c) :
    rigSection (baseChange R c K) t (sectionBaseChange K ε) ≫ (shiftIso c τ t).hom =
      rigSection (baseChange R c K) (t ≫ τ.val) (sectionBaseChange K ε) := by
  have nat : (sectionBaseChange K ε).val ≫ baseChangeSnd c τ =
      τ.val ≫ (sectionBaseChange K ε).val := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeSnd_over_curve, sectionBaseChange_coe_fst, Category.assoc,
        sectionBaseChange_coe_fst, ← Category.assoc, τ.property]
    · rw [Category.assoc, baseChangeSnd_over_test, ← Category.assoc, sectionBaseChange_coe_snd,
        Category.id_comp, Category.assoc, sectionBaseChange_coe_snd, Category.comp_id]
  apply pullback.hom_ext
  · rw [Category.assoc, shift_fst, ← Category.assoc, BaseChange.rigSection_fst',
      BaseChange.rigSection_fst', Category.assoc, nat, Category.assoc]
  · rw [Category.assoc, shift_snd, BaseChange.rigSection_snd', BaseChange.rigSection_snd']

/-- Transport along the second projection after base change. -/
def move {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
    (a : SchemeHomOver t (baseChange R y K)) :
    SchemeHomOver (t ≫ τ.val) (baseChange R y K) :=
  ⟨a.val ≫ baseChangeSnd y τ, by
    change (_ ≫ _) ≫ pullback.snd y _ = _
    rw [Category.assoc, baseChangeSnd_over_test, ← Category.assoc, a.property]⟩

variable (ε : SchemeHomOver (𝟙 _) c) (D : RelativePic0Designation R c)
  (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
  (hK : RepresentsRelSubPic (baseChange R c K) (sectionBaseChange K ε)
    (algEquivZeroCut (baseChange R c K) (sectionBaseChange K ε)) (D.baseChange K))
  (hp : Nonempty (hK.poincare.L ≅ (BaseChange.ofR c ε K
    (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R K), pullback.condition⟩)).L))

include h hp in
theorem shiftPoint (a : SchemeHomOver t (D.baseChange K).toBase) :
    Nonempty ((Scheme.Modules.pullback (shiftIso c τ t).hom).obj
      (hK.poincare.pullbackAlong (move τ t D.toBase a)).L ≅
        (hK.poincare.pullbackAlong a).L) := by
  let b := move τ t D.toBase a
  let s := t ≫ τ.val
  let j := (shiftIso c τ t).hom
  let u := (BaseChange.κ c K t).hom
  let v := (BaseChange.κ c K s).hom
  let i := baseChangeSnd c (fstPoint c K D t a)
  let k := baseChangeSnd c (fstPoint c K D s b)
  have same : (j ≫ v) ≫ k = u ≫ i := by
    apply pullback.hom_ext
    · dsimp only [k, i, u, v, j]
      rw [Category.assoc, Category.assoc, baseChangeSnd_over_curve, BaseChange.κ_hom_fst,
        ← Category.assoc, shift_fst, Category.assoc, baseChangeSnd_over_curve, Category.assoc,
        baseChangeSnd_over_curve, BaseChange.κ_hom_fst]
    · have proj : (fstPoint c K D s b).val = (fstPoint c K D t a).val := by
        unfold fstPoint
        change (a.val ≫ baseChangeSnd D.toBase τ) ≫ _ = _
        exact (Category.assoc _ _ _).trans
          (congrArg (a.val ≫ ·) (baseChangeSnd_over_curve _ _))
      dsimp only [k, i, u, v, j]
      rw [Category.assoc, Category.assoc, baseChangeSnd_over_test,
        ← Category.assoc (BaseChange.κ c K s).hom,
        BaseChange.κ_hom_snd, ← Category.assoc, shift_snd, proj, Category.assoc,
        baseChangeSnd_over_test, ← Category.assoc, BaseChange.κ_hom_snd]
  exact ⟨(Scheme.Modules.pullback j).mapIso (poincareOfRIso c ε K D h hK hp s b) ≪≫
    (Scheme.Modules.pullbackComp j v).app ((Scheme.Modules.pullback k).obj h.poincare.L) ≪≫
    Stacks.Cech.pullbackSquareIso i k u (j ≫ v) same h.poincare.L ≪≫
    (poincareOfRIso c ε K D h hK hp t a).symm⟩

end ScalarRestriction

open ScalarRestriction

theorem baseChangeSnd_comp_restrictHom_eq_of_baseChangeSnd_comp
    {R : Type u} [CommRing R] (κ : Type u) [CommRing κ] [Algebra R κ]
    {𝔛 𝔛₀ : Scheme.{u}} {x : 𝔛 ⟶ Spec (CommRingCat.of R)} {x₀ : 𝔛₀ ⟶ Spec (CommRingCat.of R)}
    {εR : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) x} {ε₀R : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) x₀}
    {D_R : RelativePic0Designation R x} {D₀ : RelativePic0Designation R x₀}
    (hD_R : RepresentsRelSubPic x εR (algEquivZeroCut x εR) D_R)
    (hD₀ : RepresentsRelSubPic x₀ ε₀R (algEquivZeroCut x₀ ε₀R) D₀)
    (hD : RepresentsRelSubPic (baseChange R x κ) (sectionBaseChange κ εR)
      (algEquivZeroCut (baseChange R x κ) (sectionBaseChange κ εR)) (D_R.baseChange κ))
    (hPD : Nonempty (hD.poincare.L ≅ (BaseChange.ofR x εR κ
      (hD_R.poincare.pullbackAlong ⟨pullback.fst D_R.toBase (specMap R κ), pullback.condition⟩)).L))
    (hD' : RepresentsRelSubPic (baseChange R x₀ κ) (sectionBaseChange κ ε₀R)
      (algEquivZeroCut (baseChange R x₀ κ) (sectionBaseChange κ ε₀R)) (D₀.baseChange κ))
    (hPD' : Nonempty (hD'.poincare.L ≅ (BaseChange.ofR x₀ ε₀R κ
      (hD₀.poincare.pullbackAlong ⟨pullback.fst D₀.toBase (specMap R κ), pullback.condition⟩)).L))
    (f : pullback x₀ (specMap R κ) ⟶ pullback x (specMap R κ)) (hf : f ≫ baseChange R x κ =
      baseChange R x₀ κ)
    (τ : SchemeHomOver (specMap R κ) (specMap R κ))
    (hcomm : baseChangeSnd x₀ τ ≫ f = f ≫ baseChangeSnd x τ) :
    (∀ hε : (sectionBaseChange κ ε₀R).val ≫ f = (sectionBaseChange κ εR).val,
      baseChangeSnd D_R.toBase τ ≫ (RepresentsRelSubPic.pullbackHom f hf hε hD hD').val =
        (RepresentsRelSubPic.pullbackHom f hf hε hD hD').val ≫ baseChangeSnd D₀.toBase τ) ∧
    (∀ ν : SchemeHomOver (D_R.baseChange κ).toBase (D₀.baseChange κ).toBase,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of κ)) (a : SchemeHomOver t (D_R.baseChange
        κ).toBase),
        Nonempty ((hD'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a ν)).L ≅
          Scheme.Modules.rigidify (rigSection (baseChange R x₀ κ) t (sectionBaseChange κ ε₀R))
            (pullback.snd (baseChange R x₀ κ) t)
            ((Scheme.Modules.pullback (curveChange f hf t)).obj (hD.poincare.pullbackAlong a).L))) →
      baseChangeSnd D_R.toBase τ ≫ ν.val = ν.val ≫ baseChangeSnd D₀.toBase τ) := by
  suffices natural : ∀ ν : SchemeHomOver (D_R.baseChange κ).toBase (D₀.baseChange κ).toBase,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of κ)) (a : SchemeHomOver t (D_R.baseChange κ).toBase),
        Nonempty ((hD'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a ν)).L ≅
          Scheme.Modules.rigidify (rigSection (baseChange R x₀ κ) t (sectionBaseChange κ ε₀R))
            (pullback.snd (baseChange R x₀ κ) t)
            ((Scheme.Modules.pullback (curveChange f hf t)).obj (hD.poincare.pullbackAlong a).L))) →
      baseChangeSnd D_R.toBase τ ≫ ν.val = ν.val ≫ baseChangeSnd D₀.toBase τ from
    ⟨fun hε => natural _ (fun t =>
      RepresentsRelSubPic.nonempty_poincare_pullbackAlong_schemeHomOverComp_pullbackHom_iso_rigidify
        f hf hε hD hD' t), natural⟩
  intro ν acts
  let t := (D_R.baseChange κ).toBase
  let s := t ≫ τ.val
  let a : SchemeHomOver t t := ⟨𝟙 _, Category.id_comp _⟩
  let a' := move τ t D_R.toBase a
  let b := postComp ν a
  let b' := move τ t D₀.toBase b
  let i := shiftIso x₀ τ t
  let j := shiftIso x τ t
  have comm : i.hom ≫ curveChange f hf s = curveChange f hf t ≫ j.hom := by
    dsimp only [i, j, s]
    apply pullback.hom_ext
    · rw [Category.assoc, curveChange_to_curve, ← Category.assoc, shift_fst, Category.assoc,
        hcomm, Category.assoc, shift_fst, ← Category.assoc (curveChange f hf t),
        curveChange_to_curve, Category.assoc]
    · rw [Category.assoc, curveChange_snd, shift_snd, Category.assoc, shift_snd, curveChange_snd]
  obtain ⟨p⟩ := shiftPoint x τ t εR D_R hD_R hD hPD a
  obtain ⟨q⟩ := shiftPoint x₀ τ t ε₀R D₀ hD₀ hD' hPD' b
  let L := (hD.poincare.pullbackAlong a').L
  let cmp := Stacks.Cech.pullbackSquareIso _ _ _ _ comm L ≪≫
    (Scheme.Modules.pullback (curveChange f hf t)).mapIso p
  let M := (hD'.poincare.pullbackAlong (postComp ν a')).L
  have comparison : (Scheme.Modules.pullback i.hom).obj M ≅ (hD'.poincare.pullbackAlong b).L :=
    (Scheme.Modules.pullback i.hom).mapIso (acts s a').some ≪≫
      pullbackRigidifyIso _ _ _ _ i.hom (shift_section x₀ τ t ε₀R) (shift_snd x₀ τ t)
        ((Scheme.Modules.pullback (curveChange f hf s)).obj L) ≪≫
      Scheme.Modules.rigidifyMapIso _ _ cmp ≪≫ (acts t a).some.symm
  have result : postComp ν a' = b' := hD'.ext_of_iso s _ _
    ⟨Scheme.Modules.isoPullbackInvOfIso i (N := M) comparison.symm ≪≫
      (Scheme.Modules.isoPullbackInvOfIso i (N := (hD'.poincare.pullbackAlong b').L) q.symm).symm⟩
  have eq := congrArg Subtype.val result
  change (𝟙 _ ≫ baseChangeSnd D_R.toBase τ) ≫ ν.val =
    (𝟙 _ ≫ ν.val) ≫ baseChangeSnd D₀.toBase τ at eq
  erw [Category.id_comp, Category.id_comp] at eq
  exact eq

end AlgebraicGeometry.RelPicard
