/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Poincare.PicardRepresentabilityPoincarePullbackIsoRigidifyNormBaseChange
public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityPostCompEqPostComp

/-! # Compatibility of postcomposition and transport with projection -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open JacobianVarieties.Picard.Proofs.FibreNormPoincare.G7PinBC
  (fstPoint projectCurve pullbackRigidifyIso)
open JacobianVarieties.Picard.Proofs.NormPoincareBaseChange.T2Sol (poincareFstIso)

namespace AlgebraicGeometry.RelPicard

theorem RepresentsRelSubPic.postComp_transport_comp_fst_eq_comp_transport_of_baseChangeIso
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {D : RelativePic0Designation R c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (hR : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hPR : Nonempty (hR.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    (W : C ≅ C) (hW' : W.inv ≫ c = c)
    (W' : pullback c (specMap R R') ≅ pullback c (specMap R R'))
    (hW'₁ : W'.hom ≫ pullback.fst c (specMap R R') = pullback.fst c (specMap R R') ≫ W.hom)
    (hW'₂' : W'.inv ≫ baseChange R c R' = baseChange R c R')
    (θ : SchemeHomOver D.toBase D.toBase)
    (hθ : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle c ε t) (hN : FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ (Scheme.Modules.pullback (curveChange (c := c) (c' := c) W.inv hW' t)).obj
          M.L ⊗
          (Scheme.Modules.pullback (pullback.snd c t)).obj Q) →
        postComp θ (h.classify t M hM) = h.classify t N hN))
    (θ' : SchemeHomOver (D.baseChange R').toBase (D.baseChange R').toBase)
    (hθ' : (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
        (M : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t) (hM :
          FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle (baseChange R c R') (sectionBaseChange R' ε) t) (hN :
          FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅
          (Scheme.Modules.pullback (curveChange (c := baseChange R c R')
            (c' := baseChange R c R') W'.inv hW'₂' t)).obj M.L ⊗
          (Scheme.Modules.pullback (pullback.snd (baseChange R c R') t)).obj Q) →
        postComp θ' (hR.classify t M hM) = hR.classify t N hN)) :
    ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R')) (v : SchemeHomOver t (D.baseChange
      R').toBase),
      (postComp θ' v).val ≫ pullback.fst D.toBase (specMap R R') = (v.val ≫ pullback.fst D.toBase
        (specMap R R')) ≫ θ.val := by
  intro T t v
  let i := BaseChange.κ c R' t
  let p := curveChange W.inv hW' (t ≫ specMap R R')
  let p' := curveChange W'.inv hW'₂' t
  let F := Scheme.Modules.pullback i.inv
  let x := fstPoint c R' D t v
  let y := fstPoint c R' D t (postComp θ' v)
  let compare := poincareFstIso c ε R' D h hR hPR t
  have w : W'.inv ≫ pullback.fst c (specMap R R') = pullback.fst c (specMap R R') ≫ W.inv :=
    by
      rw [Iso.inv_comp_eq, ← Category.assoc, hW'₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have sq : i.hom ≫ p = p' ≫ i.hom :=
    projectCurve c R' t (pullback.fst c (specMap R R')) i.hom
      (BaseChange.κ_hom_fst c R' t) (BaseChange.κ_hom_snd c R' t) W.inv hW' W'.inv hW'₂' w
  have comm : i.inv ≫ p' = p ≫ i.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, sq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have snd : i.inv ≫ pullback.snd (baseChange R c R') t = pullback.snd c (t ≫ specMap R R') := by
    rw [← BaseChange.κ_hom_snd c R' t, Iso.inv_hom_id_assoc]
  change y.val = (postComp θ x).val
  apply congrArg Subtype.val
  apply h.ext_of_iso
  exact ⟨compare (postComp θ' v) ≪≫
    F.mapIso (hR.transportAtPoint W'.inv hW'₂' θ' hθ' v).some ≪≫
    pullbackRigidifyIso _ _ _ _ _ (BaseChange.rigSection_κ_inv c ε R' t) snd
      ((Scheme.Modules.pullback p').obj (hR.poincare.pullbackAlong v).L) ≪≫
    Scheme.Modules.rigidifyMapIso (rigSection c (t ≫ specMap R R') ε)
      (pullback.snd c (t ≫ specMap R R'))
      (Stacks.Cech.pullbackSquareIso _ _ _ _ comm (hR.poincare.pullbackAlong v).L ≪≫
        (Scheme.Modules.pullback p).mapIso (compare v).symm) ≪≫
    (h.transportAtPoint W.inv hW' θ hθ x).some.symm⟩

end AlgebraicGeometry.RelPicard
