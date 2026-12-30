/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.RelativeDivisorEqAlgebraicEquivalence
public import Nyll.AlgebraicCurves.Geometry.Curves.GeometricGenusClosureComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal

/-! # Pullback of algebraically equivalent relative divisors -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.RelEffCartierDiv

/-- A relation between two divisor bundles survives arbitrary change of the parameter. -/
theorem pullbackTwistedRelation {C S T T' : Scheme.{u}} {f : C ⟶ S} [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] {t : T ⟶ S} {t' : T' ⟶ S} (a : T' ⟶ T) (w : a ≫ t = t')
    {m n : ℕ} {D : RelEffCartierDiv f m t} {E : RelEffCartierDiv f n t}
    {L : (pullback f t).Modules} (e : Nonempty (L ⊗ D.lineBundle ≅ E.lineBundle)) :
    Nonempty ((Scheme.Modules.pullback (mapOnProdOver f a w)).obj L ⊗
      (D.pullbackAlong a w).lineBundle ≅ (E.pullbackAlong a w).lineBundle) := by
  let j := mapOnProdOver f a w
  let F := Scheme.Modules.pullback j
  have cmp {r : ℕ} (B : RelEffCartierDiv f r t) :
      Nonempty (F.obj B.lineBundle ≅ (B.pullbackAlong a w).lineBundle) :=
    Scheme.IdealSheafData.IsInvertible.nonempty_pullback_invModule_iso j B.isInvertible_I
      (B.pullbackAlong a w).isInvertible_I
  exact ⟨((Scheme.Modules.pullbackTensorObjIso j L D.lineBundle ≪≫
    whiskerLeftIso _ (cmp D).some).symm ≪≫ F.mapIso e.some) ≪≫ (cmp E).some⟩

theorem eq_of_isAlgEquivZero_pullback_mapOnProdOver_of_nonempty_tensor_lineBundle_iso_lineBundle
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
      [GeometricallyIntegral f]
    {T' : Type u} [Field T'] (x : Spec (CommRingCat.of T') ⟶ S)
    {r₁ r₂ : ℕ} (E₁ : RelEffCartierDiv f r₁ x) (E₂ : RelEffCartierDiv f r₂ x)
    (ℒ : (pullback f x).Modules) (hℒ : Scheme.Modules.IsInvertible ℒ)
    (e : Nonempty (ℒ ⊗ E₂.lineBundle ≅ E₁.lineBundle))
    (K : Type u) [Field K] [IsAlgClosed K] [Algebra T' K]
    (h0 : IsAlgEquivZero (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap T' K)) ≫ x))
      ((Scheme.Modules.pullback (mapOnProdOver f (Spec.map (CommRingCat.ofHom (algebraMap T' K)))
        (rfl : Spec.map (CommRingCat.ofHom (algebraMap T' K)) ≫ x = _))).obj ℒ)) :
    r₁ = r₂ := by
  let a := Spec.map (CommRingCat.ofHom (algebraMap T' K))
  let p := pullback.snd f (a ≫ x)
  have : IsIntegral (pullback f (a ≫ x)) := GeometricallyIntegral.isIntegral_of_subsingleton p
  have : SmoothOfRelativeDimension 1 p := SmoothOfRelativeDimension.pullback_snd 1 f (a ≫ x)
  obtain ⟨V⟩ := SmoothProperCurve.exists_twoAffineOpenCover_of_field K p
  exact eq_of_isAlgEquivZero_of_nonempty_tensor_lineBundle_iso_lineBundle (a ≫ x) V
    (E₁.pullbackAlong a rfl) (E₂.pullbackAlong a rfl) _ (hℒ.pullback _) h0
    (pullbackTwistedRelation (D := E₂) (E := E₁) a rfl e)

end AlgebraicGeometry.RelEffCartierDiv
