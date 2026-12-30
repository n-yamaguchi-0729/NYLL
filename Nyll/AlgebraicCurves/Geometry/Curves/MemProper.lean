/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Curves.MemSeparated
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveHomCompEq

/-! # Curve-stable subsets of the points of a proper scheme -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

theorem mem_of_isProper_of_forall_smoothProperCurve_mem
    {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsProper y] [IsIntegral Y]
    (S : Set (Spec (CommRingCat.of k) ⟶ Y))
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (hy₀ : y₀ ≫ y = 𝟙 _) (h₀ : y₀ ∈ S)
    (hS : ∀ (C : Scheme.{u}) (c : C ⟶ Spec (CommRingCat.of k)) [IsProper c]
      [SmoothOfRelativeDimension 1 c] [IsIntegral C] (ψ : C ⟶ Y), ψ ≫ y = c →
      ∀ p q : Spec (CommRingCat.of k) ⟶ C, p ≫ c = 𝟙 _ → q ≫ c = 𝟙 _ → p ≫ ψ ∈ S → q ≫ ψ ∈ S)
    (y₁ : Spec (CommRingCat.of k) ⟶ Y) (hy₁ : y₁ ≫ y = 𝟙 _) : y₁ ∈ S := by
  refine mem_of_isSeparated_of_forall_smoothProperCurve_opens_mem y S y₀ hy₀ h₀ ?_ y₁ hy₁
  intro C c _ _ _ U f baseEq p q hp hq
  have : Nonempty U := ⟨p (IsLocalRing.closedPoint k)⟩
  obtain ⟨g, hg, restrict⟩ := extend_open_smooth_curve c y U f baseEq
  rw [← restrict, ← Category.assoc, ← Category.assoc]
  exact hS C c g hg (p ≫ U.ι) (q ≫ U.ι)
    ((Category.assoc _ _ _).trans hp) ((Category.assoc _ _ _).trans hq)

end AlgebraicGeometry
