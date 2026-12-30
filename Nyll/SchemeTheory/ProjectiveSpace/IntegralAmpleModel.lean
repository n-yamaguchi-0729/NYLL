/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.AmpleStage
public import Nyll.SchemeTheory.ProjectiveSpace.SmoothModel
import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres

/-!
# Enlarging the coefficient ring inside the given field

For a smooth proper model with integral generic geometric fibre,
base change to any intermediate coefficient ring has integral total
space. We retain the original line bundle comparison, without any
compatibility condition on the chosen equations of the model.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

open Scheme.Modules

/-- The dominant image of an irreducible scheme in a scheme smooth
over a reduced affine scheme determines an integral total space. -/
theorem isIntegral_of_dominant_of_smooth_affine {X V S : Scheme.{u}} [IsIntegral X]
    (a : X ⟶ V) [IsDominant a] (g : V ⟶ S) [Smooth g] [IsAffine S] [IsReduced S] :
    IsIntegral V := by
  have : IsReduced V := isReduced_of_smooth_of_isAffine g
  have : IrreducibleSpace V := by
    rw [irreducibleSpace_def]
    have h := ((IrreducibleSpace.isIrreducible_univ X).image a a.continuous.continuousOn).closure
    rw [Set.image_univ, (IsDominant.denseRange (f := a)).closure_range] at h
    exact h
  exact isIntegral_of_irreducibleSpace_of_isReduced V

/-- Enlarge the coefficient algebra to any intermediate subalgebra
without losing a chosen ample line bundle or the original fibre. -/
theorem exists_integral_ample_model_of_subalgebra
    {R K : Type u} [CommRing R] [Field K] [Algebra R K]
    {X U : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of K)) (u : U ⟶ Spec (.of R))
    [IsProper u] (m : ℕ) [SmoothOfRelativeDimension m u]
    (b : X ⟶ U) (hb : IsPullback b p u (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {M : U.Modules} (hM : IsInvertible M) (ha : @IsAmple U M hM.stacksLine)
    (S : Subalgebra R K) :
    ∃ (V : Scheme.{u}) (v : V ⟶ Spec (.of S)) (a : X ⟶ V) (N : V.Modules)
      (hN : IsInvertible N), IsIntegral V ∧ IsProper v ∧ SmoothOfRelativeDimension m v ∧
      IsPullback a p v (Spec.map (CommRingCat.ofHom (algebraMap S K))) ∧
      @IsAmple V N hN.stacksLine ∧
      Nonempty ((Scheme.Modules.pullback b).obj M ≅ (Scheme.Modules.pullback a).obj N) := by
  let s := Spec.map (CommRingCat.ofHom (algebraMap R S))
  let t := Spec.map (CommRingCat.ofHom (algebraMap S K))
  let π := Limits.pullback.fst u s
  let v := Limits.pullback.snd u s
  have ht : t ≫ s = Spec.map (CommRingCat.ofHom (algebraMap R K)) := (Spec.map_comp _ _).symm
  have h : IsPullback b p u (t ≫ s) := ht.symm ▸ hb
  have hπ : IsPullback π v u s := IsPullback.of_hasPullback u s
  let a := hπ.lift b (p ≫ t) (by rw [h.w, Category.assoc])
  have h₁ : IsPullback a p v t := h.of_right' hπ
  have h₂ : a ≫ π = b := hπ.lift_fst _ _ _
  have : IsAffineHom π := MorphismProperty.of_isPullback (P := @IsAffineHom) hπ.flip
    (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R S)))))
  have : IsDominant t := isDominant_specMap_subalgebra S
  have : SmoothOfRelativeDimension m v :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension m) hπ inferInstance
  have : Smooth v := SmoothOfRelativeDimension.smooth m v
  have : IsDominant a := isDominant_of_smooth_model h₁
  exact ⟨_, v, a, _, hM.pullback π, isIntegral_of_dominant_of_smooth_affine a v,
    MorphismProperty.of_isPullback (P := @IsProper) hπ inferInstance,
    inferInstance, h₁, hM.isAmple_pullback_of_isAffineHom ha π,
    ⟨(pullbackCongr h₂.symm).app M ≪≫ (pullbackComp a π).symm.app M⟩⟩

end AlgebraicGeometry
