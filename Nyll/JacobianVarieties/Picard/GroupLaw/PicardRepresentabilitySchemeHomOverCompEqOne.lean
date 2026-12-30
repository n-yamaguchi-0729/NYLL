/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.Deformation.NormCurveChangeDualNumberIsoUnit
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify

/-! # The identity section of the relative Picard scheme -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section



namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

/-- A trivial bundle still represents the neutral point after normalization. -/
theorem eq_one_of_normalized_trivial {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t D.toBase)
    {L : (pullback c t).Modules} (w : Nonempty ((h.poincare.pullbackAlong x).L ≅
      Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t) L))
    (triv : Nonempty (L ≅ 𝟙_ (pullback c t).Modules)) :
    x = (relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one t := by
  let σ := rigSection c t ε
  let e := triv.some
  let restrict := (Scheme.Modules.pullback σ).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso σ
  have one := h.nonempty_pullbackAlong_one_iso (P := algEquivZeroGroupCut c ε) t
  apply h.ext_of_iso
  exact ⟨w.some ≪≫ Scheme.Modules.rigidifyIsoOfTrivialization σ (pullback.snd c t) L restrict ≪≫
    e ≪≫ one.some.symm⟩

theorem schemeHomOverComp_eq_one_of_dualNumber_of_classifies_rigidify_normModule_of_finrank_eq_char
    {κ : Type u} [Field κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    {C C' : Scheme.{u}} [IsIntegral C] [IsIntegral C']
    {c : C ⟶ Spec (CommRingCat.of κ)} {c' : C' ⟶ Spec (CommRingCat.of κ)}
    [LocallyOfFiniteType c] (𝒱 : C.TwoAffineOpenCover)
    (hC : ∀ Z : Set C, IsClosed Z → Z ≠ Set.univ → Z.Finite)
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of κ))) c} {ε' : SchemeHomOver (𝟙 (Spec
      (CommRingCat.of κ))) c'}
    {D : RelativePic0Designation κ c} {D' : RelativePic0Designation κ c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (h' : RepresentsRelSubPic c' ε'
      (algEquivZeroCut c' ε') D')
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (hd : ∀ x : C, π.finrank x = p)
    (hinj : ∀ x₁ x₂ : C', IsClosed ({x₁} : Set C') → IsClosed ({x₂} : Set C') → π.base x₁ = π.base
      x₂ → x₁ = x₂)
    (N : SchemeHomOver D'.toBase D.toBase)
    (hN : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of κ)) (a : SchemeHomOver t D'.toBase),
      Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a N)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          (Scheme.Modules.normModule (curveChange π hπ t) p (h'.poincare.pullbackAlong a).L)))
    (u : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap κ (DualNumber κ)))) D'.toBase)
    (hu : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom κ κ κ).toRingHom) ≫ u.val =
      ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').one (𝟙 _)).val) :
    NeronModelInfra.schemeHomOverComp u N =
      (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one
        (Spec.map (CommRingCat.ofHom (algebraMap κ (DualNumber κ)))) := by
  have red : dualNumberReduction κ κ ≫ u.val =
      ((relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').one
        (Scheme.TwoAffineOpenCover.specMap κ κ)).val := by
    unfold Scheme.TwoAffineOpenCover.specMap
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact hu
  let M := h'.kernelRepresentative κ u red
  apply h.eq_one_of_normalized_trivial _ (hN _ u)
  exact nonempty_normModule_curveChange_dualNumber_iso_unit_of_finrank_eq_char_of_forall_isClosed_eq
    c c' 𝒱 hC π hπ hd hinj M.val.L M.val.isInvertible M.property

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
