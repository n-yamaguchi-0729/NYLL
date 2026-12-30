/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionsInjective

/-! # Distinct graph sections with specified factorization -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.SmoothProperCurve

theorem exists_sections_injective_comp_fst_eq_comp_of_tensorProduct_algEquiv_pi
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (R' : Type u) [CommRing R'] [Algebra R R'] [Nontrivial R']
    (B : Type u) [CommRing B] [Algebra R B] (d : ℕ) (φ : R' ⊗[R] B ≃ₐ[R'] (Fin d → R'))
    (z : Spec (.of B) ⟶ C) [Mono z] (hz : z ≫ c = Spec.map (CommRingCat.ofHom (algebraMap R B))) :
    ∃ σ : Fin d → SchemeHomOver (𝟙 _) (baseChange R c R'),
      Function.Injective σ ∧ ∀ m, ∃ y : Spec (.of R') ⟶ Spec (.of B),
        (σ m).val ≫ pullback.fst c (specMap R R') = y ≫ z := by
  obtain ⟨u, separate⟩ := splitFactors φ
  let x (i : Fin d) := schemeHomOverComp (u i)
    (show SchemeHomOver (specMap R B) c from ⟨z, hz⟩)
  refine ⟨fun i => graphOfPoint (x i), ?_, fun i => ⟨(u i).val, graphOfPoint_fst (x i)⟩⟩
  intro i j h
  apply separate R' (𝟙 _)
  simp only [Category.id_comp]
  apply (cancel_mono z).mp
  exact (graphOfPoint_fst (x i)).symm.trans
    ((congrArg (fun a : SchemeHomOver (𝟙 _) (baseChange R c R') =>
      a.val ≫ pullback.fst c (specMap R R')) h).trans (graphOfPoint_fst (x j)))

end AlgebraicGeometry.SmoothProperCurve
