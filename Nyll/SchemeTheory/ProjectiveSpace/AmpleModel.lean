/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.AmpleStage
public import Nyll.SchemeTheory.ProjectiveSpace.SmoothModel
public import Nyll.SchemeTheory.Descent.IntegerSubalgebraModels
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothProjectiveVariety
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic

/-!
# Spreading out a polarized smooth proper scheme

A positive power of the line bundle is the restriction of the
hyperplane sheaf. Projective space is defined using the integral
model. Descending a map into its base change therefore identifies
the same invertible module on both sides. The coefficient subalgebra
retains the inverse of the coefficient prime.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits
open Stacks.AmpleProjectiveImmersion Stacks.AlgebraicGeometry.RelativeSerreVanishing

namespace AlgebraicGeometry

open Scheme.Modules

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))

private theorem exists_ample_model_of_pullback
    {R : Type u} [CommRing R] [Algebra R K] {Y Z : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Smooth f] (π : X ⟶ Y)
    (hp : IsPullback π p f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (q : Z ⟶ Spec (.of R)) [LocallyOfFinitePresentation q]
    (g : X ⟶ Z) (hg : g ≫ q = π ≫ f) {M : Z.Modules} (hM : IsInvertible M)
    (ha : @IsAmple X ((Scheme.Modules.pullback g).obj M) (hM.pullback g).stacksLine) :
    ∃ (T : Subalgebra R K), T.FG ∧
      ∃ (U : Scheme.{u}) (u : U ⟶ Spec (.of T)) (b : X ⟶ U) (v : U ⟶ Z),
        IsProper u ∧ Smooth u ∧
        IsPullback b p u (Spec.map (CommRingCat.ofHom (algebraMap T K))) ∧
        b ≫ v = g ∧ @IsAmple U ((Scheme.Modules.pullback v).obj M)
          (hM.pullback v).stacksLine := by
  let e := hp.isoPullback
  have he : e.inv ≫ π = Limits.pullback.fst f _ := hp.isoPullback_inv_fst
  have heq : (e.inv ≫ g) ≫ q = Limits.pullback.fst f _ ≫ f := by
    rw [Category.assoc, hg, ← Category.assoc, he]
  have ha' := (hM.pullback g).isAmple_pullback_of_isAffineHom ha e.inv
  obtain ⟨T, hT, U, u, a, b, v, hU, hb, hv, hvA⟩ :=
    SubalgebraStages.exists_ample_stage (K := K) f q (e.inv ≫ g) heq hM
      (((hM.pullback g).pullback e.inv).isAmple_of_iso (hM.pullback (e.inv ≫ g))
        ((pullbackComp e.inv g).app M) ha')
  refine ⟨T, hT, U, u, e.hom ≫ b, v,
    MorphismProperty.of_isPullback (P := @IsProper) hU inferInstance,
    MorphismProperty.of_isPullback (P := @Smooth) hU inferInstance, ?_, ?_, hvA⟩
  · have h : IsPullback e.hom p (Limits.pullback.snd f _) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨hp.isoPullback_hom_snd.trans (Category.comp_id _).symm⟩
    simpa only [Category.id_comp] using h.paste_horiz hb
  · rw [Category.assoc, hv, Iso.hom_inv_id_assoc]

/-- Spreading out a fixed embedding through the projective space over
the first coefficient stage preserves its hyperplane sheaf. -/
private theorem exists_ample_model_of_embedding
    (R : Subalgebra ℤ K) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    [IsProper f] [Smooth f] (π : X ⟶ Y)
    (hp : IsPullback π p f (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    {d : ℕ} (hd : 0 < d) {n : ℕ} (i : X ⟶ projectiveSpaceOver n (Spec (.of K)))
    (e : L.tensorPow d ≅ (Scheme.Modules.pullback i).obj
      (projectiveSpaceTwistingSheaf n (Spec (.of K)))) :
    ∃ (T : Subalgebra R K), T.FG ∧
      ∃ (U : Scheme.{u}) (u : U ⟶ Spec (.of T)) (b : X ⟶ U) (M : U.Modules)
        (hM : IsInvertible M), IsProper u ∧ Smooth u ∧
        IsPullback b p u (Spec.map (CommRingCat.ofHom (algebraMap T K))) ∧
        @IsAmple U M hM.stacksLine ∧
        Nonempty (L.tensorPow d ≅ (Scheme.Modules.pullback b).obj M) := by
  let S := Spec (.of R)
  let P := projectiveSpaceOver n S
  let W := projectiveSpaceTwistingSheaf n S
  have hW : IsInvertible W := isInvertible_of_stacksLine _
    (Stacks.ProjectiveSpace.isInvertibleModule_projectiveSpaceTwistingSheaf n S)
  let z := i ≫ projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K))
  let g := liftOver (π ≫ f) z
  let q := (P ↘ S)
  have : Smooth q := projectiveSpaceOver.smooth n S
  have hg : g ≫ q = π ≫ f := by
    change g ≫ (projectiveSpaceOver n S ↘ S) = _
    rw [Stacks.HProjective.over_projectiveSpaceOver]
    exact liftOver_fst _ _
  let e' : L.tensorPow d ≅ (Scheme.Modules.pullback g).obj W := e ≪≫
    (pullbackComp i (projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of K)))).app
      (twistingSheafAtUniverse n) ≪≫
    (pullbackCongr (liftOver_snd (π ≫ f) z).symm).app (twistingSheafAtUniverse n) ≪≫
    (pullbackComp g (projectiveSpaceOver.toIntegralAtUniverse n S)).symm.app
      (twistingSheafAtUniverse n)
  obtain ⟨T, hT, U, u, b, v, hu, hs, hb, hv, hA⟩ :=
    exists_ample_model_of_pullback p f π hp q g hg hW
      (hL.isAmple_of_iso_tensorPow ha hd (hW.pullback g) e')
  exact ⟨T, hT, U, u, b, _, hW.pullback v, hu, hs, hb, hA,
    ⟨e' ≪≫ (pullbackCongr hv.symm).app W ≪≫ (pullbackComp b v).symm.app W⟩⟩

/-- Every sufficiently large power of an ample line bundle on a smooth
proper scheme descends, along with the scheme and the relative dimension,
to a finitely generated integer subalgebra in which the prime is a unit. -/
theorem exists_ample_model_of_isAmple [IsProper p] (m : ℕ) [SmoothOfRelativeDimension m p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    {ℓ : ℕ} (hℓ : IsUnit (ℓ : K)) :
    ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ T : Subalgebra ℤ K, T.FG ∧ IsUnit (ℓ : T) ∧
        ∃ (U : Scheme.{u}) (u : U ⟶ Spec (.of T)) (b : X ⟶ U) (M : U.Modules)
          (hM : IsInvertible M), IsProper u ∧ SmoothOfRelativeDimension m u ∧
          IsPullback b p u (Spec.map (CommRingCat.ofHom (algebraMap T K))) ∧
          @IsAmple U M hM.stacksLine ∧
          Nonempty (L.tensorPow d ≅ (Scheme.Modules.pullback b).obj M) := by
  classical
  have : Smooth p := SmoothOfRelativeDimension.smooth m p
  obtain ⟨R, hR, hsub, Y, f, π, hf, hs, hp⟩ :=
    exists_int_subalgebra_isPullback_of_proper_smooth p {(ℓ : K)⁻¹}
  have hr : (ℓ : K)⁻¹ ∈ R := hsub (Finset.mem_singleton_self _)
  have hRℓ : IsUnit (ℓ : R) := by
    refine IsUnit.of_mul_eq_one ⟨(ℓ : K)⁻¹, hr⟩ ?_
    apply Subtype.ext
    change algebraMap R K (ℓ : R) * (ℓ : K)⁻¹ = (1 : K)
    rw [map_natCast, mul_inv_cancel₀ hℓ.ne_zero]
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  obtain ⟨d₀, hd₀, h⟩ := exists_isClosedImmersion_projectiveSpaceOver_of_isAmple p L
    ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  obtain ⟨n, i, -, -, ⟨e⟩⟩ := h d hd
  obtain ⟨e₀⟩ := nonempty_tensorPowModule_iso L d
  obtain ⟨T, hT, U, u, b, M, hM, hu, hsm, hb, hA, he⟩ :=
    exists_ample_model_of_embedding p R f π hp hL ha (hd₀.trans hd) i (e₀.symm ≪≫ e)
  have : Algebra.FiniteType ℤ R := (Subalgebra.fg_iff_finiteType _).mp hR
  have : Algebra.FiniteType R T := (Subalgebra.fg_iff_finiteType _).mp hT
  have hfg : Algebra.FiniteType ℤ T :=
    Algebra.FiniteType.trans (R := ℤ) (S := R) (A := T) inferInstance inferInstance
  have hTℓ : IsUnit (ℓ : T) := by
    simpa only [map_natCast] using hRℓ.map (algebraMap R T)
  have := isDominant_specMap_subalgebra T
  exact ⟨T.restrictScalars ℤ, (Subalgebra.fg_iff_finiteType _).mpr hfg, hTℓ,
    U, u, b, M, hM, hu, smoothOfRelativeDimension_of_dominant_baseChange hb m, hb, hA, he⟩

end AlgebraicGeometry
