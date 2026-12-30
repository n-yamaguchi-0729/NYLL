/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.ReducedLocalBase
public import Nyll.JacobianVarieties.Picard.RelJacobianSmoothOfRelativeDimensionOneFiniteMapData

/-! # Smoothness of the relative Jacobian in relative dimension one -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

open AlgebraicGeometry.SmoothProperCurve

open AlgebraicCurve
namespace AlgebraicGeometry

theorem exists_relJacobian_of_smoothOfRelativeDimension_one
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [_root_.IsReduced R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    ∃ (J : Scheme.{u}) (f : J ⟶ Spec (CommRingCat.of R)) (L : RelativeGroupLaw R f)
      (aj : SchemeHomOver c f),
      AbelianSchemePropertyBundle R f ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
        L.mul t x y = L.mul t y x) ∧
      ε.val ≫ aj.val = (L.one (𝟙 (Spec (CommRingCat.of R)))).val ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (i : R →+* K)
        (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F] (M : CurveModel K F)
        (e : M.C ⟶ pullback c (Spec.map (CommRingCat.ofHom i))) [IsIso e],
        e ≫ pullback.snd c (Spec.map (CommRingCat.ofHom i)) = M.toBase →
        ∃ pts : Pic0 K F ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom i)) f,
          (∀ x y : Pic0 K F,
            pts (x + y) = L.mul (Spec.map (CommRingCat.ofHom i)) (pts x) (pts y)) ∧
          ∀ (x s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}),
            s.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) =
              Spec.map (CommRingCat.ofHom i) ≫ ε.val →
            ∃ D : Divisor.degZero (K := K) (F := F),
              (D : Divisor K F) =
                Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
              (pts (Pic0.mk D)).val =
                x.val ≫ e ≫ pullback.fst c (Spec.map (CommRingCat.ofHom i)) ≫ aj.val :=
  exists_relJacobian_of_picard R c ε (exists_representsRelSubPic_of_reducedLocalRing R c ε)

end AlgebraicGeometry
