/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.InversePairSections
public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityHomClassifiesRigidifyPullbackCurveChange

/-! # Functoriality of changes of curve and section -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.ChangeRigidification

noncomputable section

namespace JacobianVarieties.Picard.Proofs.InversePairIsoSections

namespace I2

open RigidifiedLineBundle

section Transform

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of
    R))) c')
  (f : C' ⟶ C) (g : C ⟶ C') (hf : f ≫ c = c') (hg : g ≫ c' = c) (hgf : g ≫ f = 𝟙 C)

/-- Transport the section along the inverse map of curves. -/
def epsT : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c' :=
  postComp (⟨g, hg⟩ : SchemeHomOver c c') ε

include hgf in
theorem epsT_comp : (epsT ε g hg).val ≫ f = ε.val :=
  (Category.assoc ε.val g f).trans ((congrArg (ε.val ≫ ·) hgf).trans (Category.comp_id _))

/-- Pull the bundle back along the curve map and twist to change its rigidification. -/
def Phi {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    RigidifiedLineBundle c' ε' t :=
  let pulled : RigidifiedLineBundle c' (epsT ε g hg) t :=
    M.pullbackCurve f hf (epsT_comp ε f g hg hgf)
  twist _ ε' pulled

theorem Phi_L {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    (Phi ε ε' f g hf hg hgf t M).L =
      (Scheme.Modules.pullback (curveChange f hf t)).obj M.L ⊗
        (Scheme.Modules.pullback (pullback.snd c' t)).obj
          (qinv (epsT ε g hg) ε'
            (M.pullbackCurve f hf (epsT_comp ε f g hg hgf))) :=
  twist_L _ ε' (M.pullbackCurve f hf (epsT_comp ε f g hg hgf))

theorem normalized {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (M : RigidifiedLineBundle c ε t) :
    Nonempty ((Phi ε ε' f g hf hg hgf t M).L ≅ (repoint ε' (curveChange f hf t) M).L) :=
  twistNormalized ε' (M.pullbackCurve f hf (epsT_comp ε f g hg hgf))

theorem Phi_congr {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε t)
    (i : Nonempty (M.L ≅ M'.L)) :
    Nonempty ((Phi ε ε' f g hf hg hgf t M).L ≅ (Phi ε ε' f g hf hg hgf t M').L) := by
  have compare := normalized ε ε' f g hf hg hgf t
  exact ⟨(compare M).some ≪≫ repointIso ε' (curveChange f hf t) (M := M) (N := M') i.some ≪≫
    (compare M').some.symm⟩

theorem Phi_natural {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε t) :
    Nonempty (((Phi ε ε' f g hf hg hgf t M).pullbackAlong ψ).L ≅
      (Phi ε ε' f g hf hg hgf t' (M.pullbackAlong ψ)).L) := by
  obtain ⟨a⟩ := pullbackAlong_congr ψ (normalized ε ε' f g hf hg hgf t M)
  obtain ⟨b⟩ := repointAlong ε' _ ψ ψ _ (curveChange_baseChangeSnd f hf ψ) M
  obtain ⟨d⟩ := normalized ε ε' f g hf hg hgf t' (M.pullbackAlong ψ)
  exact ⟨a ≪≫ b ≪≫ d.symm⟩

theorem Phi_cut {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (Phi ε ε' f g hf hg hgf t M) :=
  (repointCut ε' _ (curveChange_snd f hf t) hM).congr
    ⟨(normalized ε ε' f g hf hg hgf t M).some.symm⟩

theorem exists_theta {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D') :
    ∃ θ : SchemeHomOver D.toBase D'.toBase,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
        (hM : FibrewiseAlgEquivZero M),
        postComp θ (h.classify t M hM) =
          h'.classify t (Phi ε ε' f g hf hg hgf t M) (Phi_cut ε ε' f g hf hg hgf t M hM) :=
  (RepresentsRelSubPic.existsUnique_hom_of_transform h' h (Phi ε ε' f g hf hg hgf)
    (fun t => Phi_congr ε ε' f g hf hg hgf t) (fun ψ => Phi_natural ε ε' f g hf hg hgf ψ)
    (fun t => Phi_cut ε ε' f g hf hg hgf t)).exists

end Transform

section Comp

variable {R : Type u} [CommRing R] {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of
    R))) c')
  (f : C' ⟶ C) (g : C ⟶ C') (hf : f ≫ c = c') (hg : g ≫ c' = c) (hgf : g ≫ f = 𝟙 C) (hfg : f ≫ g =
    𝟙 C')

include hgf in
theorem curveChange_comp_eq_id {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    curveChange (c := c') (c' := c) g hg t ≫ curveChange (c := c) (c' := c') f hf t = 𝟙 _ := by
  unfold curveChange
  rw [pullback.map_comp]
  apply pullback.hom_ext <;>
    simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, hgf, Category.id_comp,
      Category.comp_id]

theorem Phi_Phi {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t)
    :
    Nonempty ((Phi ε' ε g f hg hf hfg t (Phi ε ε' f g hf hg hgf t M)).L ≅ M.L) := by
  let L : RigidifiedLineBundle c' (epsT ε g hg) t := M.pullbackCurve f hf (epsT_comp ε f g hg hgf)
  let Q := qinv _ ε' L
  let r := curveChange g hg t
  let p := curveChange f hf t
  let N := (Phi ε ε' f g hf hg hgf t M).pullbackCurve g hg (epsT_comp ε' g f hf hfg)
  refine untwist N M (qinv_isInvertible _ ε' L) (Scheme.Modules.pullbackTensorObjIso r L.L
    ((Scheme.Modules.pullback (pullback.snd c' t)).obj Q) ≪≫ (?_ ⊗ᵢ ?_))
  · exact (Scheme.Modules.pullbackComp r p).app M.L ≪≫
      (Scheme.Modules.pullbackCongr (curveChange_comp_eq_id f g hf hg hgf t)).app M.L ≪≫
      (Scheme.Modules.pullbackId _).app M.L
  · exact (Scheme.Modules.pullbackComp r _).app Q ≪≫
      (Scheme.Modules.pullbackCongr (curveChange_snd g hg t)).app Q

theorem comp_eq_id {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')
    (θ : SchemeHomOver D.toBase D'.toBase)
    (hθ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
        (hM : FibrewiseAlgEquivZero M),
        postComp θ (h.classify t M hM) =
          h'.classify t (Phi ε ε' f g hf hg hgf t M) (Phi_cut ε ε' f g hf hg hgf t M hM))
    (θ' : SchemeHomOver D'.toBase D.toBase)
    (hθ' : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c' ε' t)
        (hM : FibrewiseAlgEquivZero M),
        postComp θ' (h'.classify t M hM) =
          h.classify t (Phi ε' ε g f hg hf hfg t M) (Phi_cut ε' ε g f hg hf hfg t M hM)) :
    θ.val ≫ θ'.val = 𝟙 D.P :=
  h.inverseAtUniversal θ θ' (hθ _ _ h.poincare_mem)
    (hθ' _ _ (Phi_cut ε ε' f g hf hg hgf _ _ h.poincare_mem))
    (Phi_Phi ε ε' f g hf hg hgf hfg h.poincare)

end Comp

end I2

end JacobianVarieties.Picard.Proofs.InversePairIsoSections

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.InversePairIsoSections

theorem exists_inverse_pair_of_iso_of_sections
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of R))) c')
    (e : C ≅ C') (he : e.hom ≫ c' = c) (he' : e.inv ≫ c = c')
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D') :
    ∃ (θ : SchemeHomOver D.toBase D'.toBase) (θ' : SchemeHomOver D'.toBase D.toBase),
      θ.val ≫ θ'.val = 𝟙 D.P ∧ θ'.val ≫ θ.val = 𝟙 D'.P ∧
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (M : RigidifiedLineBundle c ε t) (hM : FibrewiseAlgEquivZero M)
        (N : RigidifiedLineBundle c' ε' t) (hN : FibrewiseAlgEquivZero N)
        (Q : T.Modules), Scheme.Modules.IsInvertible Q →
        Nonempty (N.L ≅ (Scheme.Modules.pullback (curveChange (c := c) (c' := c') e.inv he' t)).obj
          M.L ⊗
          (Scheme.Modules.pullback (pullback.snd c' t)).obj Q) →
        postComp θ (h.classify t M hM) = h'.classify t N hN := by
  obtain ⟨p, hp⟩ := I2.exists_theta ε ε' e.inv e.hom he' he e.hom_inv_id h h'
  obtain ⟨q, hq⟩ := I2.exists_theta ε' ε e.hom e.inv he he' e.inv_hom_id h' h
  refine ⟨p, q, I2.comp_eq_id ε ε' e.inv e.hom he' he e.hom_inv_id e.inv_hom_id h h' p hp q hq,
    I2.comp_eq_id ε' ε e.hom e.inv he he' e.inv_hom_id e.hom_inv_id h' h q hq p hp, ?_⟩
  intro T t M m N n Q inv eN
  let L := M.pullbackCurve e.inv he' (I2.epsT_comp ε e.inv e.hom he e.hom_inv_id)
  exact (hp t M m).trans (h'.classifyOfIso _ _ _ _ n
    (RigidifiedLineBundle.twistCompare L N inv eN.some))

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
