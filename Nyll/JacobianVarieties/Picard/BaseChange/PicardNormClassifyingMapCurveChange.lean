/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityCompMulEqMulCompClassifiesRigidifyNorm
public import Nyll.JacobianVarieties.Picard.BaseChange.IsPullbackBaseChangeSndCurveChange
public import Nyll.JacobianVarieties.Picard.BaseChange.PicardRepresentabilityPostCompEqPostComp

/-! # The classifying map for the Picard norm under a change of curve -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.NormChange

noncomputable section

namespace JacobianVarieties.Picard.Proofs.NormCurveMap.CorrEndAux

open JacobianVarieties.Picard.Proofs.PostCompositionTransport.RTNAux

variable {R : Type v} [CommRing R] {C E : Scheme.{v}}
  {c : C ⟶ Spec (CommRingCat.of R)} {y : E ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  (p e : E ⟶ C) (hp : p ≫ c = y) (he : e ≫ c = y)
  [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]
  (d : ℕ) (hd : ∀ x : C, p.finrank x = d)

/-- The rigidified bundle pulled back to the new curve. -/
abbrev pulled {T : Scheme.{v}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t) :
    (pullback y t).Modules :=
  (Scheme.Modules.pullback (curveChange e he t)).obj M.L

theorem pulled_isInvertible {T : Scheme.{v}} {t : T ⟶ Spec (CommRingCat.of R)}
    (M : RigidifiedLineBundle c ε t) :
    Scheme.Modules.IsInvertible (pulled e he M) :=
  M.isInvertible.pullback (curveChange e he t)

theorem hfae {T : Scheme.{v}} {t : T ⟶ Spec (CommRingCat.of R)} (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M) :
    ∀ (k : Type v) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
      IsAlgEquivZero (fibreAt y t s)
        ((Scheme.Modules.pullback (pullback.fst (pullback.snd y t) s)).obj (pulled e he M)) :=
  cutL_curveChange e he t (cutL_of_mem M hM)

include hd

theorem hinv {T : Scheme.{v}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    Scheme.Modules.IsInvertible (Scheme.Modules.normModule (curveChange p hp t) d (pulled e he M))
      :=
  (degreeOnTest p hp d hd t).line (pulled_isInvertible e he M)

/-- The classifying morphism associated to the pulled-back bundle. -/
def Phi {T : Scheme.{v}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t) :
    RigidifiedLineBundle c ε t :=
  (degreeOnTest p hp d hd t).normalized ε (pulled_isInvertible e he M)

theorem hcongr {T : Scheme.{v}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε t)
    (h : Nonempty (M.L ≅ M'.L)) :
    Nonempty ((Phi (ε := ε) p e hp he d hd t M).L ≅ (Phi (ε := ε) p e hp he d hd t M').L) :=
  ⟨Scheme.Modules.rigidifyMapIso (rigSection c t ε) (pullback.snd c t)
    ((Scheme.Modules.normModuleFunctor (curveChange p hp t) d).mapIso
      ((Scheme.Modules.pullback (curveChange e he t)).mapIso h.some))⟩

theorem hcut {T : Scheme.{v}} (t : T ⟶ Spec (CommRingCat.of R)) (M : RigidifiedLineBundle c ε t)
    (hM : FibrewiseAlgEquivZero M) : FibrewiseAlgEquivZero (Phi (ε := ε) p e hp he d hd t M) :=
  FibrewiseAlgEquivZero.ofInvertible_normModule_curveChange (ε := ε) p hp d hd _
    (pulled_isInvertible e he M) (hfae e he M hM) (hinv p e hp he d hd t M)

theorem hnat {T T' : Scheme.{v}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) (M : RigidifiedLineBundle c ε t) :
    Nonempty (((Phi (ε := ε) p e hp he d hd t M).pullbackAlong ψ).L ≅
      (Phi (ε := ε) p e hp he d hd t' (M.pullbackAlong ψ)).L) := by
  obtain ⟨q⟩ := (degreeOnTest p hp d hd t).specialize
    (isPullback_baseChangeSnd_curveChange p hp ψ) (pulled_isInvertible e he M)
    (Stacks.Cech.pullbackSquareIso _ _ _ _ (curveChange_baseChangeSnd e he ψ).symm M.L)
  exact ⟨(RigidifiedLineBundle.nonempty_ofInvertible_pullbackAlong_iso (ε := ε) ψ
      (hinv p e hp he d hd t M)).some
    ≪≫ Scheme.Modules.rigidifyMapIso (rigSection c t' ε) (pullback.snd c t') q⟩

end JacobianVarieties.Picard.Proofs.NormCurveMap.CorrEndAux

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormCurveMap.CorrEndAux in
theorem exists_hom_classifies_rigidify_normModule_pullback_curveChange
    {R : Type u} [CommRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of
      R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {E : Scheme.{u}} (y : E ⟶ Spec (CommRingCat.of R)) (p e : E ⟶ C) (hp : p ≫ c = y) (he : e ≫ c =
      y)
    [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] (d : ℕ) (hd : ∀ x : C, p.finrank x = d) :
    ∃ u : SchemeHomOver D.toBase D.toBase,
      ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (b : SchemeHomOver t D.toBase),
        Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp b u)).L ≅
          Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
            (Scheme.Modules.normModule (curveChange (c := c) (c' := y) p hp t) d
              ((Scheme.Modules.pullback (curveChange (c := c) (c' := y) e he t)).obj
                (h.poincare.pullbackAlong b).L))) := by
  obtain ⟨u, law, _⟩ := RepresentsRelSubPic.existsUnique_hom_of_transform h h
    (Phi (ε := ε) p e hp he d hd) (hcongr (ε := ε) p e hp he d hd)
    (hnat (ε := ε) p e hp he d hd) (hcut (ε := ε) p e hp he d hd)
  refine ⟨u, ?_⟩
  intro S t b
  exact h.transformPoint h (Phi (ε := ε) p e hp he d hd) (hcut (ε := ε) p e hp he d hd)
    u law b _ ((algEquivZeroCut c ε).pullback_mem _ _ b _ h.poincare_mem) ⟨Iso.refl _⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
