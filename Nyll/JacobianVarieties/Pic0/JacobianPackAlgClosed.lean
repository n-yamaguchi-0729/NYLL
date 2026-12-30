/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Models.Construction.BasicPerfectField
public import Nyll.JacobianVarieties.Picard.Representability.CurveModelPicardRepresentabilityAbelJacobi

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Pic0.RelativeGroupLawEquivCurveModel

/-! # Jacobian multiplication from the universal pair of sections -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicCurve

private theorem multiplicationOnPairs {K : Type u} [Field K] {J : Scheme.{u}}
    {c : J ⟶ Spec (CommRingCat.of K)} (G : RelativeGroupLaw K c) :
    ∃ m : pullback c c ⟶ J, ∀ {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
      (x y : SchemeHomOver t c),
      (G.mul t x y).val = pullback.lift x.val y.val (x.property.trans y.property.symm) ≫ m := by
  let q := pullback.fst c c ≫ c
  let l : SchemeHomOver q c := ⟨pullback.fst c c, rfl⟩
  let r : SchemeHomOver q c := ⟨pullback.snd c c, pullback.condition.symm⟩
  refine ⟨(G.mul q l r).val, ?_⟩
  intro T t x y
  let z := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have overBase : z ≫ q = t := (pullback.lift_fst_assoc _ _ _ c).trans x.property
  have hl : GoodReductionJacobian.schemeHomOverComp z overBase l = x :=
    Subtype.ext (pullback.lift_fst _ _ _)
  have hr : GoodReductionJacobian.schemeHomOverComp z overBase r = y :=
    Subtype.ext (pullback.lift_snd _ _ _)
  have natural := G.mul_natural q t z overBase l r
  rw [hl, hr] at natural
  exact congrArg Subtype.val natural.symm

namespace AlgebraicCurve.Pic0

theorem exists_jacobianPack_of_isAlgClosed
    (K F : Type*) [Field K] [Field F] [Algebra K F]
    [IsAlgClosed K]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] :
    ∃ (J : AlgebraicGeometry.Scheme) (c : J ⟶ AlgebraicGeometry.Spec (CommRingCat.of K)),
      AlgebraicGeometry.Smooth c ∧ AlgebraicGeometry.IsProper c ∧ ConnectedSpace J ∧
      ∃ (mul : CategoryTheory.Limits.pullback c c ⟶ J)
        (pts : Pic0 K F ≃
          {σ : AlgebraicGeometry.Spec (CommRingCat.of K) ⟶ J // σ ≫ c = 𝟙 _}),
        ∀ x y : Pic0 K F, (pts (x + y)).val =
          CategoryTheory.Limits.pullback.lift (pts x).val (pts y).val
            ((pts x).property.trans (pts y).property.symm) ≫ mul := by
  obtain ⟨M⟩ := CurveModel.nonempty_of_perfectField K F hfg
  obtain ⟨v⟩ := M.nonempty_place
  obtain ⟨J, c, G, _, points, family, _, _, add, _⟩ :=
    exists_relativeGroupLaw_equiv_of_curveModel K F M (M.pointEquivPlace.symm v)
  have connected : ConnectedSpace J := by
    let b := IsLocalRing.closedPoint K
    have all : c ⁻¹' {b} = (Set.univ : Set J) :=
      Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
    exact connectedSpace_iff_univ.mpr (all ▸ family.connectedFibres b)
  obtain ⟨m, eval⟩ := multiplicationOnPairs G
  refine ⟨J, c, family.smooth, family.proper, connected, m, points, ?_⟩
  intro x y
  exact (congrArg Subtype.val (add x y)).trans (eval (points x) (points y))

end AlgebraicCurve.Pic0
