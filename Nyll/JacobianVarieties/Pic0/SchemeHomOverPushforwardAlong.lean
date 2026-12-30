/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Finsupp.Ext
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.Abel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeFunctionField
public import Nyll.AlgebraicCurves.Models.FunctionFields.FiniteFlatHomAlgHom
public import Nyll.JacobianVarieties.Picard.Representability.NormHomAbelJacobi

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero
import Nyll.AlgebraicCurves.Divisors.Maps.MapFibers
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral

/-!
# The norm on Jacobians and pushforward of divisors

Normalize divisors on the source curve at its marked place. This lets us
compare two homomorphisms out of a free abelian group. On a generator the
image is the difference of two points on the target, so the norm formula
for Abel–Jacobi maps gives exactly the required equality.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian

namespace AlgebraicCurve.Pic0

private theorem compareOnPlaces {K : Type u} [Field K] [IsAlgClosed K]
    {F : Type v} [Field F] [Algebra K F] [IsCurveOver K F]
    {A : Type*} [AddGroup A] (b : Place K F)
    (l r : Divisor.degZero (K := K) (F := F) →+ A)
    (agree : ∀ (w : Place K F) (Z : Divisor.degZero (K := K) (F := F)),
      Z.val = Finsupp.single w 1 - Finsupp.single b 1 → l Z = r Z)
    (Z : Divisor.degZero (K := K) (F := F)) : l Z = r Z := by
  classical
  let fix := normalizeAt b (IsCurveOver.deg_eq_one_of_isAlgClosed b)
  have compare (D : Divisor K F) : l (fix D) = r (fix D) := by
    induction D using Finsupp.induction with
    | zero => rw [map_zero, map_zero, map_zero]
    | single_add w n D _ _ ih =>
      have generator : l (fix (Finsupp.single w 1)) = r (fix (Finsupp.single w 1)) := by
        apply agree w
        change Finsupp.single w (1 : ℤ) -
          Divisor.degree (Finsupp.single w (1 : ℤ)) • Finsupp.single b 1 = _
        rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one,
          mul_one, one_smul]
      rw [← Finsupp.smul_single_one w n, map_add, map_zsmul, map_add, map_add,
        map_zsmul, map_zsmul, generator, ih]
  have fixed : fix Z.val = Z := by
    apply Subtype.ext
    change Z.val - Divisor.degree Z.val • Finsupp.single b 1 = Z.val
    rw [Divisor.mem_degZero.mp Z.property, zero_smul, sub_zero]
  exact (congrArg l fixed.symm).trans ((compare Z.val).trans (congrArg r fixed))

/-- A finite map of curve function fields induces the representing Picard pushforward morphism. -/
theorem exists_schemeHomOver_pushforwardAlong_of_representsRelSubPic
    (K : Type u) [Field K] [IsAlgClosed K]
    (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F] (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D)
    (aj : SchemeHomOver M.toBase D.toBase)
    (haj : ∀ (K' : Type u) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
        (x : SchemeHomOver t M.toBase),
      Nonempty ((h.poincare.pullbackAlong
          ⟨x.val ≫ aj.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) aj.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint M.toBase x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M.toBase (t ≫ s.val)
            ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.property).trans (Category.comp_id
              t)))).idealModule))
    (F' : Type w) [Field F'] [Algebra K F'] [IsCurveOver K F'] (M' : CurveModel K F')
    (s' : {q : Spec (CommRingCat.of K) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _})
    (D' : RelativePic0Designation K M'.toBase)
    (h' : RepresentsRelSubPic M'.toBase s' (algEquivZeroCut M'.toBase s') D')
    (aj' : SchemeHomOver M'.toBase D'.toBase)
    (haj' : ∀ (K' : Type u) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
        (x : SchemeHomOver t M'.toBase),
      Nonempty ((h'.poincare.pullbackAlong
          ⟨x.val ≫ aj'.val, (Category.assoc _ _ _).trans ((congrArg
            (x.val ≫ ·) aj'.property).trans x.property)⟩).L ≅
        (RelEffCartierDiv.ofPoint M'.toBase x.val x.property).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M'.toBase (t ≫ s'.val)
            ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s'.property).trans (Category.comp_id
              t)))).idealModule))
    (φ : F →ₐ[K] F') (hφi : φ.toRingHom.IsIntegral) :
    ∃ N : SchemeHomOver D'.toBase D.toBase,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t D'.toBase),
        NeronModelInfra.schemeHomOverComp
            ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M'.toBase s') h').mul
              t x y) N =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul t
            (NeronModelInfra.schemeHomOverComp x N) (NeronModelInfra.schemeHomOverComp y N)) ∧
      ∀ (pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase)
        (pts' : Pic0 K F' ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D'.toBase),
        (∀ x y : Pic0 K F, pts (x + y) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul _
            (pts x) (pts y)) →
        (∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
          ∃ Dv : Divisor.degZero (K := K) (F := F),
            (Dv : Divisor K F) =
              Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
            (pts (Pic0.mk Dv)).val = x.val ≫ aj.val) →
        (∀ x y : Pic0 K F', pts' (x + y) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M'.toBase s') h').mul _
            (pts' x) (pts' y)) →
        (∀ x : {q : Spec (CommRingCat.of K) ⟶ M'.C // q ≫ M'.toBase = 𝟙 _},
          ∃ Dv : Divisor.degZero (K := K) (F := F'),
            (Dv : Divisor K F') =
              Finsupp.single (M'.pointEquivPlace x) 1 - Finsupp.single (M'.pointEquivPlace s') 1 ∧
            (pts' (Pic0.mk Dv)).val = x.val ≫ aj'.val) →
        ∀ Dv : Divisor.degZero (K := K) (F := F'),
          (pts (Pic0.mk ⟨Divisor.pushforwardAlong φ hφi Dv,
              Divisor.pushforwardAlong_mem_degZero φ hφi Dv.property⟩)).val =
            (pts' (Pic0.mk Dv)).val ≫ N.val := by
  let : Algebra K M'.C.functionField := M'.functionFieldAlgebra
  have : Algebra.EssFiniteType K F' :=
    (Algebra.EssFiniteType.iff_of_algEquiv M'.ffAlgEquiv).mpr
      (essFiniteType_functionField M'.toBase)
  have finite := finiteAlong_of_isIntegral φ hφi
  obtain ⟨π, over, fin, flat, fp, rank, _, restrict, _⟩ :=
    CurveModel.exists_finite_flat_hom_of_algHom M M' φ hφi finite
  obtain ⟨N, law, _, norm⟩ := RepresentsRelSubPic.exists_normHom_abelJacobi
    M.toBase s D h aj (haj K (𝟙 _)) M'.toBase s' D' h' aj' (haj' K (𝟙 _)) π over
    (finrankAlong K φ) rank
  refine ⟨N, law, ?_⟩
  intro pts pts' add origin add' origin' E
  let G := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h
  let := G.pointGroup (𝟙 (Spec (CommRingCat.of K)))
  let A := Additive (SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase)
  let target : Divisor.degZero (K := K) (F := F) →+ A :=
    AddMonoidHom.mk' (fun Z => Additive.ofMul (pts (Pic0.mk Z))) (by
      intro Z W
      rw [Pic0.mk_add]
      exact congrArg Additive.ofMul (add _ _))
  let source : Divisor.degZero (K := K) (F := F') →+ A :=
    AddMonoidHom.mk' (fun Z => Additive.ofMul
      (NeronModelInfra.schemeHomOverComp (pts' (Pic0.mk Z)) N)) (by
        intro Z W
        rw [Pic0.mk_add, add']
        exact congrArg Additive.ofMul (law (𝟙 _) _ _))
  let push : Divisor.degZero (K := K) (F := F') →+ Divisor.degZero (K := K) (F := F) :=
    AddMonoidHom.mk' (fun Z => ⟨Divisor.pushforwardAlong φ hφi Z.val,
      Divisor.pushforwardAlong_mem_degZero φ hφi Z.property⟩)
      (fun Z W => Subtype.ext (map_add (Divisor.pushforwardAlong φ hφi) Z.val W.val))
  let image (y : SchemeHomOver (𝟙 _) M'.toBase) : SchemeHomOver (𝟙 _) M.toBase :=
    ⟨y.val ≫ π, by rw [Category.assoc, over, y.property]⟩
  have coord (y : SchemeHomOver (𝟙 _) M'.toBase) :
      M.pointEquivPlace (image y) = (M'.pointEquivPlace y).restrictAlong φ hφi := by
    obtain ⟨_, eq⟩ := restrict (pointEquivClosedPoint M'.toBase y)
    rw [CurveModel.pointEquivPlace_apply, CurveModel.pointEquivPlace_apply, ← eq]
    exact congrArg M.placeOfPoint (Subtype.ext rfl)
  suffices same : (target.comp push) E = source E from
    congrArg (fun a : A => (Additive.toMul a).val) same
  refine compareOnPlaces (M'.pointEquivPlace s') (target.comp push) source ?_ E
  intro w Z desc
  obtain ⟨y, rfl⟩ := M'.pointEquivPlace.surjective w
  obtain ⟨Y, formY, pointY⟩ := origin (image y)
  obtain ⟨B, formB, pointB⟩ := origin (image s')
  obtain ⟨W, formW, pointW⟩ := origin' y
  have sum : push Z + B = Y := by
    apply Subtype.ext
    change Divisor.pushforwardAlong φ hφi Z.val + B.val = Y.val
    rw [desc, map_sub, Divisor.pushforwardAlong_single_one_of_isAlgClosed φ hφi finite,
      Divisor.pushforwardAlong_single_one_of_isAlgClosed φ hφi finite, formB, formY, coord, coord]
    abel
  change target (push Z) = source Z
  suffices eq : target (push Z) + target B = source Z + target B from add_right_cancel eq
  rw [← map_add, sum]
  have atZ : (pts' (Pic0.mk Z)).val = y.val ≫ aj'.val :=
    (congrArg (fun T => (pts' (Pic0.mk T)).val) (Subtype.ext (desc.trans formW.symm))).trans pointW
  apply Additive.toMul.injective
  have normalized := (norm y).symm
  refine Eq.trans ?_ (normalized.trans ?_)
  · exact Subtype.ext pointY
  exact congrArg₂ (G.mul (𝟙 _))
    (Subtype.ext (congrArg (· ≫ N.val) atZ.symm)) (Subtype.ext pointB.symm)

end AlgebraicCurve.Pic0
