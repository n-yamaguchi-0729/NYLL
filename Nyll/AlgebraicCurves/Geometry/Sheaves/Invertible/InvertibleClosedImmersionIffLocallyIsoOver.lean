/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.GroupLaw.Translation
public import Nyll.SchemeTheory.Modules.PresheafInternalHom
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Nyll.SchemeTheory.Modules.Tensor.PresheafPullbackMonoidal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleClosedImmersionIffLocallyIsoOverUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoTensorUnitSectionNeZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual

import Nyll.SchemeTheory.CategoryTheory.TensorInverseIso

/-! # Closed locus of local isomorphism of two lines -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

section

variable {Y Z : Scheme.{u}} {A B D : Y.Modules}

private theorem pairAfter (e : B ⊗ D ≅ 𝟙_ Y.Modules) (g : Z ⟶ Y) :
    Nonempty ((Modules.pullback g).obj B ⊗ (Modules.pullback g).obj D ≅ 𝟙_ Z.Modules) :=
  ⟨(pullbackTensorObjIso g B D).symm ≪≫ (Modules.pullback g).mapIso e ≪≫
    pullbackTensorUnitObjIso g⟩

private theorem ratioAt (e : B ⊗ D ≅ 𝟙_ Y.Modules) (g : Z ⟶ Y)
    {W : Scheme.{u}} (j : W ⟶ Z) :
    Nonempty ((Modules.pullback j).obj ((Modules.pullback g).obj (A ⊗ D)) ≅
      (Modules.pullback j).obj (𝟙_ Z.Modules)) ↔
    Nonempty ((Modules.pullback j).obj ((Modules.pullback g).obj A) ≅
      (Modules.pullback j).obj ((Modules.pullback g).obj B)) := by
  let G := Modules.pullback g
  let J := Modules.pullback j
  obtain ⟨p⟩ := pairAfter e g
  obtain ⟨q⟩ := pairAfter p j
  let k := J.mapIso (pullbackTensorObjIso g A D) ≪≫ pullbackTensorObjIso j (G.obj A) (G.obj D)
  constructor
  · rintro ⟨t⟩
    exact ⟨(compareTensorInverseSides (k.symm ≪≫ t ≪≫ pullbackTensorUnitObjIso j)
      ((β_ _ _) ≪≫ q)).symm⟩
  · rintro ⟨t⟩
    exact ⟨k ≪≫ whiskerRightIso t _ ≪≫ q ≪≫ (pullbackTensorUnitObjIso j).symm⟩

private theorem ratioLocal {T : Scheme.{u}} (q : Z ⟶ T) (e : B ⊗ D ≅ 𝟙_ Y.Modules)
    (g : Z ⟶ Y) :
    LocallyIsoOver q ((Modules.pullback g).obj (A ⊗ D)) (𝟙_ Z.Modules) ↔
    LocallyIsoOver q ((Modules.pullback g).obj A) ((Modules.pullback g).obj B) :=
  forall_congr' fun _ => exists_congr fun U =>
    and_congr_right fun _ => ratioAt e g (q ⁻¹ᵁ U).ι

private theorem unitsOfField {K : Type u} [Field K] (q : Z ⟶ Spec (.of K))
    (bij : Function.Bijective q.appTop) (x : Γ(Z, ⊤)) (hx : x ≠ 0) : IsUnit x := by
  let f : K →+* Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ q.appTop).hom
  have surj : Function.Surjective f :=
    bij.surjective.comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).surjective
  obtain ⟨a, rfl⟩ := surj x
  exact (isUnit_iff_ne_zero.mpr (show a ≠ 0 from fun h => hx (by rw [h, map_zero]))).map f

end

theorem exists_isClosedImmersion_forall_iff_locallyIsoOver_of_flat_of_isProper
    {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of R))
    [IsProper c] [Flat c] [GeometricallyIntegral c]
    (hH0 : ∀ (B : Type u) [CommRing B] [Algebra R B],
      Function.Bijective (Limits.pullback.snd c (Spec.map (CommRingCat.ofHom (algebraMap R
        B)))).appTop)
    {T : Scheme.{u}} [IsLocallyNoetherian T] (t : T ⟶ Spec (CommRingCat.of R))
    (M M' : (Limits.pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hM' : Scheme.Modules.IsInvertible M') :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ T), IsClosedImmersion ι ∧
      ∀ {T' : Scheme.{u}} (ψ : T' ⟶ T),
        (∃ z : T' ⟶ Z, z ≫ ι = ψ) ↔
          Scheme.Modules.LocallyIsoOver (Limits.pullback.snd (Limits.pullback.snd c t) ψ)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M)
            ((Scheme.Modules.pullback (Limits.pullback.fst (Limits.pullback.snd c t) ψ)).obj M') :=
  by
    obtain ⟨D, hD, ⟨pair⟩⟩ := hM'.exists_tensor_inverse
    have hL := hM.tensor hD
    obtain ⟨P, hP, ⟨invPair⟩⟩ := hL.exists_tensor_inverse
    obtain ⟨Z, i, closed, test⟩ :=
      exists_isClosedImmersion_forall_iff_locallyIsoOver_unit_of_flat_of_isProper
        c hH0 t (M ⊗ D) P hL hP (by
          intro K _ k hs hp
          let g := Limits.pullback.fst (Limits.pullback.snd c t) k
          let q := Limits.pullback.snd (Limits.pullback.snd c t) k
          have : IsIntegral (Limits.pullback (Limits.pullback.snd c t) k) :=
            GeometricallyIntegral.geometrically_isIntegral (f := Limits.pullback.snd c t) k _ _
              (IsPullback.of_hasPullback _ _)
          have direct : Function.Bijective (Limits.pullback.snd c (k ≫ t)).appTop := by
            obtain ⟨a, eq⟩ := Spec.map_surjective (k ≫ t)
            rw [← eq]
            let : Algebra R K := a.hom.toAlgebra
            exact hH0 K
          have bij : Function.Bijective q.appTop := by
            unfold q
            rw [← pullbackLeftPullbackSndIso_hom_snd c t k, Scheme.Hom.comp_appTop]
            have : IsIso (pullbackLeftPullbackSndIso c t k).hom.appTop :=
              Scheme.Γ.map_isIso (pullbackLeftPullbackSndIso c t k).hom.op
            exact (ConcreteCategory.bijective_of_isIso
              (pullbackLeftPullbackSndIso c t k).hom.appTop).comp direct
          obtain ⟨p⟩ := pairAfter invPair g
          obtain ⟨d⟩ := (hL.pullback g).dualIsoOfPairing p
          obtain ⟨x, hx⟩ := hp
          apply nonempty_iso_tensorUnit_of_section_ne_zero_of_dual_section_ne_zero
            (unitsOfField q bij) _ (hL.pullback g) hs
          refine ⟨d.inv.app ⊤ x, fun h => hx ?_⟩
          exact (ConcreteCategory.bijective_of_isIso (d.inv.app ⊤)).injective
            (h.trans (map_zero _).symm)) (by
          intro Y g h
          obtain ⟨p⟩ := pairAfter invPair g
          exact h.map fun f => (λ_ _).symm ≪≫ whiskerRightIso f.symm _ ≪≫ p)
    exact ⟨Z, i, closed, fun {_} ψ => (test ψ).trans (ratioLocal _ pair _)⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
