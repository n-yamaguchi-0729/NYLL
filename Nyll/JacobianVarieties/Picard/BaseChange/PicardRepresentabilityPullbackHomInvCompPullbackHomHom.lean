/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Representability.InversePairSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback

/-! # Pullback of represented families along inverse curve maps -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.ChangeRigidification

noncomputable section

namespace JacobianVarieties.Picard.Proofs.PullbackInverse.Sub2

variable {R : Type u} [CommRing R]
variable {C C' : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}

theorem curveChange_comp {C'' : Scheme.{u}} {c'' : C'' ⟶ Spec (CommRingCat.of R)}
    (f : C' ⟶ C) (hf : f ≫ c = c') (g : C'' ⟶ C') (hg : g ≫ c' = c'')
    (k : C'' ⟶ C) (hk : k ≫ c = c'') (hgf : g ≫ f = k)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    curveChange (c := c') (c' := c'') g hg t ≫ curveChange (c := c) (c' := c') f hf t
      = curveChange (c := c) (c' := c'') k hk t := by
  unfold curveChange
  rw [pullback.map_comp]
  apply pullback.hom_ext <;>
    simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, hgf, Category.id_comp]

theorem curveChange_id {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    curveChange (c := c) (c' := c) (𝟙 C) (Category.id_comp c) t = 𝟙 _ :=
  pullback.map_id

theorem comp_eq_id (f : C' ⟶ C) (hf : f ≫ c = c') (hεf : ε'.val ≫ f = ε.val)
    (g : C ⟶ C') (hg : g ≫ c' = c) (hεg : ε.val ≫ g = ε'.val) (hgf : g ≫ f = 𝟙 C)
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D') :
    (RepresentsRelSubPic.pullbackHom f hf hεf h h').val ≫
      (RepresentsRelSubPic.pullbackHom g hg hεg h' h).val = 𝟙 D.P := by
  have cancel := (curveChange_comp f hf g hg (𝟙 C) (Category.id_comp c) hgf D.toBase).trans
    (curveChange_id (c := c) D.toBase)
  refine h.inverseAtUniversal _ _
    (RepresentsRelSubPic.postComp_pullbackHom_classify f hf hεf h h' _ _ h.poincare_mem)
    (RepresentsRelSubPic.postComp_pullbackHom_classify g hg hεg h' h _ _
      (FibrewiseAlgEquivZero.pullbackCurve f hf hεf h.poincare_mem)) ?_
  exact ⟨(Scheme.Modules.pullbackComp _ _).app h.poincare.L ≪≫
    (Scheme.Modules.pullbackCongr cancel).app h.poincare.L ≪≫
    (Scheme.Modules.pullbackId _).app h.poincare.L⟩

end JacobianVarieties.Picard.Proofs.PullbackInverse.Sub2

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.PullbackInverse.Sub2 in
theorem pullbackHom_inv_comp_pullbackHom_hom_of_iso
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    (e : C ≅ C') (he : e.hom ≫ c' = c) (he' : e.inv ≫ c = c')
    (hε : ε.val ≫ e.hom = ε'.val) (hε' : ε'.val ≫ e.inv = ε.val)
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D') :
    (RepresentsRelSubPic.pullbackHom e.inv he' hε' h h').val ≫
      (RepresentsRelSubPic.pullbackHom e.hom he hε h' h).val = 𝟙 D.P ∧
    (RepresentsRelSubPic.pullbackHom e.hom he hε h' h).val ≫
      (RepresentsRelSubPic.pullbackHom e.inv he' hε' h h').val = 𝟙 D'.P := by
  constructor
  · exact comp_eq_id e.inv he' hε' e.hom he hε e.hom_inv_id h h'
  · exact comp_eq_id e.hom he hε e.inv he' hε' e.inv_hom_id h' h

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
