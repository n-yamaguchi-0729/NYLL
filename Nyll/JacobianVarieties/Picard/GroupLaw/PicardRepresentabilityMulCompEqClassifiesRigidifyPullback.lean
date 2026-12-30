/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityMulCompEqClassifiesRigidifyNorm
import Nyll.AlgebraicCurves.Geometry.Schemes.BaseChange.HomPullbackKerPowInvModuleIso
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackFoldrTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealModuleTensorInvModuleIso

/-! # Classification of the rigidified pullback under multiplication -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard
open AlgebraicCurves.Geometry.Schemes.Proofs
open Scheme_Hom_nonempty_pullback_ker_pow_invModule_iso_of_isIso.AlgebraicGeometry.BCKerGlue
  (ker_comap_eq_ker)

noncomputable section

namespace JacobianVarieties.Picard.Proofs.PointPullback.GenPullIsoAJ

open JacobianVarieties.Picard.Proofs.NormPointMultiplication.P3aNormAJ (graphImage)

theorem pullGraph {R : Type u} [CommRing R] {T : Scheme.{u}} {C C' : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R))
    (c' : C' ⟶ Spec (CommRingCat.of R)) [IsSeparated c] [IsSeparated c']
    (t : T ⟶ Spec (CommRingCat.of R))
    [SmoothOfRelativeDimension 1 (pullback.snd c t)]
    [SmoothOfRelativeDimension 1 (pullback.snd c' t)]
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsIso π]
    (y : T ⟶ C) (hy : y ≫ c = t)
    (y' : T ⟶ C')
    (hy' : y' ≫ c' = t)
    (hyy : y' ≫ π = y) :
    Nonempty ((Scheme.Modules.pullback (curveChange π hπ t)).obj
      (RelEffCartierDiv.ofPoint c y hy).lineBundle ≅
        (RelEffCartierDiv.ofPoint c' y' hy').lineBundle) ∧
      Nonempty ((Scheme.Modules.pullback (curveChange π hπ t)).obj
        (RelEffCartierDiv.ofPoint c y hy).idealModule ≅
        (RelEffCartierDiv.ofPoint c' y' hy').idealModule) := by
  have : IsIso (curveChange π hπ t) := by
    unfold curveChange
    infer_instance
  have eq := ker_comap_eq_ker
    (curveChange π hπ t) _ _ (graphImage π hπ hy hy' hyy)
  exact Scheme.Modules.TwistComparison.both (curveChange π hπ t)
    (RelEffCartierDiv.ofPoint c y hy).isInvertible_I_of_smooth_projection
    (RelEffCartierDiv.ofPoint c' y' hy').isInvertible_I_of_smooth_projection eq

/-- Evaluate the middle pair of four tensor factors. -/
def contractPair {X : Scheme.{u}} (A : X.Modules) {I B : X.Modules} (C : X.Modules)
    (i : I ⊗ B ≅ 𝟙_ X.Modules) : (A ⊗ I) ⊗ (B ⊗ C) ≅ A ⊗ C :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso
    (α_ A I B ≪≫ whiskerLeftIso A i ≪≫ ρ_ A) C

end JacobianVarieties.Picard.Proofs.PointPullback.GenPullIsoAJ

namespace AlgebraicGeometry.RelPicard.RepresentsRelSubPic

open JacobianVarieties.Picard.Proofs.NormPointMultiplication.P3aNormAJ (forgetOverField) in
open JacobianVarieties.Picard.Proofs.PointPullback.GenPullIsoAJ in
theorem mul_comp_eq_of_classifies_rigidify_pullback_of_ofPoint_of_isIso
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)}
    {c' : C' ⟶ Spec (CommRingCat.of R)} [IsSeparated c] [IsSeparated c']
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    {ε' : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c'}
    {D : RelativePic0Designation R c} {D' : RelativePic0Designation R c'}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (h' : RepresentsRelSubPic c' ε' (algEquivZeroCut c' ε') D')
    (π : C' ⟶ C) (hπ : π ≫ c = c') [IsIso π]
    (N : SchemeHomOver D.toBase D'.toBase)
    (hN : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t D.toBase),
      Nonempty ((h'.poincare.pullbackAlong (NeronModelInfra.schemeHomOverComp a N)).L ≅
        Scheme.Modules.rigidify (rigSection c' t ε') (pullback.snd c' t)
          ((Scheme.Modules.pullback (curveChange π hπ t)).obj (h.poincare.pullbackAlong a).L)))
    {K : Type u} [Field K] (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
    [SmoothOfRelativeDimension 1 (pullback.snd c t)]
    [SmoothOfRelativeDimension 1 (pullback.snd c' t)]
    (y : SchemeHomOver t c) (y' xe : SchemeHomOver t c')
    (hy' : y'.val ≫ π = y.val) (hxe : xe.val ≫ π = t ≫ ε.val)
    (a : SchemeHomOver t D.toBase)
    (ha : Nonempty ((h.poincare.pullbackAlong a).L ≅
      (RelEffCartierDiv.ofPoint c y.val y.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c (t ≫ ε.val)
          ((Category.assoc _ _ _).trans
            ((congrArg (t ≫ ·) ε.property).trans (Category.comp_id t)))).idealModule))
    (b g : SchemeHomOver t D'.toBase)
    (hb : Nonempty ((h'.poincare.pullbackAlong b).L ≅
      (RelEffCartierDiv.ofPoint c' xe.val xe.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c' (t ≫ ε'.val)
          ((Category.assoc _ _ _).trans
            ((congrArg (t ≫ ·) ε'.property).trans (Category.comp_id t)))).idealModule))
    (hg : Nonempty ((h'.poincare.pullbackAlong g).L ≅
      (RelEffCartierDiv.ofPoint c' y'.val y'.property).lineBundle ⊗
        (RelEffCartierDiv.ofPoint c' (t ≫ ε'.val)
          ((Category.assoc _ _ _).trans
            ((congrArg (t ≫ ·) ε'.property).trans (Category.comp_id t)))).idealModule)) :
    (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c' ε') h').mul t
      (NeronModelInfra.schemeHomOverComp a N) b = g := by
  have base : (t ≫ ε.val) ≫ c = t := by rw [Category.assoc, ε.property, Category.comp_id]
  have div := (pullGraph c c' t π hπ y.val y.property y'.val y'.property hy').1
  have ideal := (pullGraph c c' t π hπ (t ≫ ε.val) base xe.val xe.property hxe).2
  have forget := forgetOverField (rigSection c' t ε') (pullback.snd c' t)
    ((h.poincare.pullbackAlong a).isInvertible.pullback (curveChange π hπ t))
  let first := (hN t a).some ≪≫ forget.some ≪≫
    (Scheme.Modules.pullback (curveChange π hπ t)).mapIso ha.some ≪≫
    Scheme.Modules.pullbackTensorObjIso (curveChange π hπ t) _ _ ≪≫ (div.some ⊗ᵢ ideal.some)
  have inv := (RelEffCartierDiv.ofPoint c' xe.val xe.property).isInvertible_I_of_smooth_projection
  have pair := inv.nonempty_module_tensor_invModule_iso
  apply h'.ext_of_iso
  exact ⟨(h'.nonempty_pullbackAlong_mul_iso (P := algEquivZeroGroupCut c' ε') t
    (postComp N a) b).some ≪≫
    (first ⊗ᵢ hb.some) ≪≫ contractPair _ _ pair.1.some ≪≫ hg.some.symm⟩

end AlgebraicGeometry.RelPicard.RepresentsRelSubPic
