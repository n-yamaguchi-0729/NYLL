/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathSections

/-!
# Prescribing the image of a path filler

The lifting property against the boundary of a prism gives the required
simplex of paths over a given image path, with both endpoints fixed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.EtaleDiagram.Hom.IsSpecial

open MonoidalCategory

variable {X Y : Scheme.{u}} {U : EtaleDiagram X allDegrees} {V : EtaleDiagram Y allDegrees}
  {f : X ⟶ Y} {φ : U.Hom V f}

/-- Relative form of the path filler used to homotopically equalize maps of hypercovers. -/
theorem exists_path_filler (hφ : φ.IsSpecial) {P : PointFamily.{u}} {i : P.ι} {n : ℕ}
    (b : P.spec i ⟶ (U.path.prior n trivial).matching)
    (y : Fin 2 → (P.spec i ⟶ U.obj n trivial)) (z : P.spec i ⟶ V.path.obj n trivial)
    (hy : ∀ e, b ≫ ((U.endpoint e).prior n trivial).matchingMap = y e ≫ U.comparison n trivial)
    (hz : b ≫ (φ.pathMap.prior n trivial).matchingMap = z ≫ V.path.comparison n trivial)
    (he : ∀ e, y e ≫ φ.app n trivial = z ≫ (V.endpoint e).app n trivial) :
    ∃ t, t ≫ U.path.comparison n trivial = b ∧
      (∀ e, t ≫ (U.endpoint e).app n trivial = y e) ∧ t ≫ φ.pathMap.app n trivial = z := by
  let p := b ≫ (U.path.prior n trivial).matchingπ
  let s (e : Fin 2) : U.sections p _⦋n⦌ := ⟨y e, by
    have eq := congrArg (· ≫ (U.prior n trivial).matchingπ) (hy e)
    rw [Category.assoc, matchingMap_π, Category.comp_id, Category.assoc, comparison_π] at eq
    exact eq.symm⟩
  let r : V.path.sections (p ≫ f) _⦋n⦌ := ⟨z, by
    have eq := congrArg (· ≫ (V.path.prior n trivial).matchingπ) hz
    rw [Category.assoc, matchingMap_π, Category.assoc z, comparison_π] at eq
    exact eq.symm.trans (Category.assoc _ _ _).symm⟩
  obtain ⟨t, ht, ht', ht''⟩ := hφ.extends_prism p (∂Δ[n])
    (fun e => SSet.yonedaEquiv.symm (s e)) (U.uncurryPath p (U.path.boundaryMap b))
    (V.uncurryPath (p ≫ f) (SSet.yonedaEquiv.symm r))
    (fun e => U.endpoint_boundaryMap b e (s e) (hy e))
    (by rw [φ.uncurryPath_postcomp, φ.pathMap.boundaryMap_postcomp b r hz]; rfl)
    (fun e => by
      rw [SSet.yonedaEquiv_symm_comp]
      exact (endMap_uncurryPath _ e r _ (he e).symm).symm)
  exact ⟨U.pathLift p t, U.pathLift_comparison b t ht,
    fun e => U.pathLift_endpoint p t e (s e) (ht' e), φ.pathLift_pathMap p t r ht''⟩

end EtaleHomotopy.EtaleDiagram.Hom.IsSpecial
