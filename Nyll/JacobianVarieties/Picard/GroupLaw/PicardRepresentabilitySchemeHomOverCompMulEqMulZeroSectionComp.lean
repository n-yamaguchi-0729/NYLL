/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.BaseChange.PicardNormClassifyingMapCurveChange

/-! # Multiplication by the zero section on the relative Picard scheme -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicGeometry.RelPicard.NormChange

noncomputable section

namespace JacobianVarieties.Picard.Proofs.NormMapGroupLaw.G5HomCrux

open JacobianVarieties.Picard.Proofs.NormCurveMap.CorrEndAux (Phi pulled_isInvertible)

variable {R : Type u} [CommRing R] {C E : Scheme.{u}}
  {c : C ⟶ Spec (CommRingCat.of R)} {cE : E ⟶ Spec (CommRingCat.of R)}
  {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
  (φ ψ : E ⟶ C) (hφ : φ ≫ c = cE) (hψ : ψ ≫ c = cE)
  [IsFinite φ] [Flat φ] [LocallyOfFinitePresentation φ]
  (d : ℕ) (hd : ∀ y : C, φ.finrank y = d)

include hd

theorem hunit {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    Nonempty ((Phi (ε := ε) φ ψ hφ hψ d hd t (RigidifiedLineBundle.unit (c := c) (ε := ε) t)).L ≅
      (RigidifiedLineBundle.unit (c := c) (ε := ε) t).L) :=
  (degreeOnTest φ hφ d hd t).normalizedUnit ε
    (pulled_isInvertible ψ hψ (RigidifiedLineBundle.unit (c := c) (ε := ε) t))
    (Scheme.Modules.pullbackUnitIso (curveChange ψ hψ t))

theorem htensor {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : RigidifiedLineBundle c ε t) :
    Nonempty ((Phi (ε := ε) φ ψ hφ hψ d hd t (M.tensor M')).L ≅
      ((Phi (ε := ε) φ ψ hφ hψ d hd t M).tensor (Phi (ε := ε) φ ψ hφ hψ d hd t M')).L) :=
  (degreeOnTest φ hφ d hd t).normalizedTensor ε
    (pulled_isInvertible ψ hψ M) (pulled_isInvertible ψ hψ M')
    (pulled_isInvertible ψ hψ (M.tensor M'))
    (Scheme.Modules.pullbackTensorObjIso (curveChange ψ hψ t) M.L M'.L)

end JacobianVarieties.Picard.Proofs.NormMapGroupLaw.G5HomCrux

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormCurveMap.CorrEndAux (Phi hcut hcongr) in
open JacobianVarieties.Picard.Proofs.NormMapGroupLaw.G5HomCrux in
theorem schemeHomOverComp_mul_eq_mul_and_zeroSection_comp_of_classifies_normModule_pullback
    {R : Type u} [CommRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of
      R))) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    {E : Scheme.{u}} (cE : E ⟶ Spec (CommRingCat.of R)) (φ ψ : E ⟶ C) (hφ : φ ≫ c = cE) (hψ : ψ ≫ c
      = cE)
    [IsFinite φ] [Flat φ] [LocallyOfFinitePresentation φ] (d : ℕ) (hd : ∀ x : C, φ.finrank x = d)
    (u : SchemeHomOver D.toBase D.toBase)
    (hu : ∀ {S : Scheme.{u}} (t : S ⟶ Spec (CommRingCat.of R)) (b : SchemeHomOver t D.toBase),
      Nonempty ((h.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp b u)).L ≅
        Scheme.Modules.rigidify (rigSection c t ε) (pullback.snd c t)
          (Scheme.Modules.normModule (curveChange (c := c) (c' := cE) φ hφ t) d
            ((Scheme.Modules.pullback (curveChange (c := c) (c' := cE) ψ hψ t)).obj
              (h.poincare.pullbackAlong b).L)))) :
    (∀ {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s D.toBase),
        NeronModelInfra.schemeHomOverComp
            ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s x y) u =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).mul s
            (NeronModelInfra.schemeHomOverComp x u) (NeronModelInfra.schemeHomOverComp y u)) ∧
      D.zeroSection ≫ u.val = D.zeroSection :=
  h.pointwiseMulAndZero (P := algEquivZeroGroupCut c ε) (P' := algEquivZeroGroupCut c ε) h
    (Phi (ε := ε) φ ψ hφ hψ d hd) (hcut (ε := ε) φ ψ hφ hψ d hd)
    (htensor (ε := ε) φ ψ hφ hψ d hd) (hunit (ε := ε) φ ψ hφ hψ d hd) u
    (hcongr (ε := ε) φ ψ hφ hψ d hd) hu

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic

attribute [-simp]
  AlgebraicCurve.RelEffDivisor.mk.injEq
  AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec
  AlgebraicCurve.UnivDivisorPack.mk.injEq
  AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec
  AlgebraicGeometry.RelEffCartierDiv.mk.injEq
  AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec
  AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I
  AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor
  AlgebraicGeometry.mapOnProdOver_fst
  AlgebraicGeometry.mapOnProdOver_fst_assoc
  AlgebraicGeometry.mapOnProdOver_id
  AlgebraicGeometry.mapOnProdOver_snd
  AlgebraicGeometry.mapOnProdOver_snd_assoc
