/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.PathSections

/-!
# Filling a boundary of paths with prescribed endpoints

The lifting problem for a boundary of paths is the extension problem from
the boundary of a prism. We carry out the reduction on test schemes and
use the extension theorem at a geometric point.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open MonoidalCategory

variable {X S : Scheme.{u}} {n : ℕ}

namespace EtaleDiagram

variable (U : EtaleDiagram X allDegrees) (b : S ⟶ (U.path.prior n trivial).matching)

/-- When an endpoint of a family of paths is prescribed on the matching
object, its cylinder map agrees with the prescription on that end. -/
theorem endpoint_boundaryMap (e : Fin 2)
    (y : U.sections (b ≫ (U.path.prior n trivial).matchingπ) _⦋n⦌)
    (h : b ≫ ((U.endpoint e).prior n trivial).matchingMap = y.val ≫ U.comparison n trivial) :
    Prism.endMap _ e ≫ U.uncurryPath _ (U.path.boundaryMap b) =
      (∂Δ[n]).ι ≫ SSet.yonedaEquiv.symm y := by
  apply boundary_hom_ext
  intro m a hm
  apply Subtype.ext
  have he := congrArg (· ≫ (U.prior n trivial).face a hm) h
  rw [Category.assoc, Hom.matchingMap_face, ← Category.assoc, Category.assoc y.val,
    comparison_face] at he
  change ((U.path.boundaryMap b).app (op ⦋m⦌) (boundarySimplex a hm)).val ≫
    (U.endpoint e).app m trivial = y.val ≫ U.map a trivial trivial
  rw [U.path.boundaryMap_app]
  exact he

/-- A prism extending the side boundary gives a path simplex with exactly
the prescribed matching point. -/
theorem pathLift_comparison
    (t : prism n ⟶ U.sections (b ≫ (U.path.prior n trivial).matchingπ))
    (h : (∂Δ[n]).ι ▷ Δ[1] ≫ t = U.uncurryPath _ (U.path.boundaryMap b)) :
    U.pathLift _ t ≫ U.path.comparison n trivial = b := by
  apply matching_ext
  · rw [Category.assoc, comparison_π, pathLift_π]
  intro m a hm
  rw [Category.assoc, comparison_face]
  exact (U.pathLift_restrict _ t _ (U.path.boundaryMap b) h
    (boundarySimplex a hm)).trans (U.path.boundaryMap_app b a hm)

end EtaleDiagram

/-- A geometric matching family of paths can be extended to a simplex
with any compatible pair of endpoints. -/
theorem Hypercover.exists_path_filler (U : Hypercover X) {P : PointFamily.{u}} {i : P.ι}
    (b : P.spec i ⟶ (U.path.prior n trivial).matching)
    (y : Fin 2 → (P.spec i ⟶ U.obj n trivial))
    (h : ∀ e, b ≫ ((U.endpoint e).prior n trivial).matchingMap = y e ≫ U.comparison n trivial) :
    ∃ t : P.spec i ⟶ U.path.obj n trivial, t ≫ U.path.comparison n trivial = b ∧
      ∀ e, t ≫ (U.endpoint e).app n trivial = y e := by
  let p := b ≫ (U.path.prior n trivial).matchingπ
  let s (e : Fin 2) : U.sections p _⦋n⦌ := ⟨y e, by
    have he := congrArg (· ≫ (U.prior n trivial).matchingπ) (h e)
    rw [Category.assoc, EtaleDiagram.Hom.matchingMap_π, Category.comp_id,
      Category.assoc, EtaleDiagram.comparison_π] at he
    exact he.symm⟩
  obtain ⟨t, ht, he⟩ := U.extends_prism p (∂Δ[n]) (fun e => SSet.yonedaEquiv.symm (s e))
    (U.uncurryPath p (U.path.boundaryMap b)) (fun e => U.endpoint_boundaryMap b e (s e) (h e))
  exact ⟨U.pathLift p t, U.pathLift_comparison b t ht, fun e => U.pathLift_endpoint p t e (s e)
    (he e)⟩

end EtaleHomotopy
