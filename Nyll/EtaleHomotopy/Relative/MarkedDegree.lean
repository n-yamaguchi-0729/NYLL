/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricPoint
public import Nyll.EtaleHomotopy.Descent.RefinementSpecial

/-!
# Prescribed pointed refinements

A surjective étale map to one level, together with a lift of the marked
simplex, determines a special refinement with this very lift in the
specified degree. In degree zero the power of lifts has just one
coordinate, irrespective of the prescribed degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.SpecialHypercover

open LevelRefinement

variable {X T A : Scheme.{u}} {x : T ⟶ X} (U : SpecialHypercover x) {n : ℕ}
  (p : A ⟶ U.cover.obj n trivial) [Etale p] [Surjective p]
  (z : T ⟶ A) (h : z ≫ p = U.markedSimplex n)

include h in
/-- Refine a degree of a marked hypercover with a prescribed lift of its
distinguished simplex. -/
theorem exists_refinement_at :
    ∃ (V : SpecialHypercover x) (a : V ⟶ U) (q : V.cover.obj n trivial ⟶ A),
      q ≫ p = a.map.down.app n trivial ∧ V.markedSimplex n ≫ q = z := by
  let D := U.cover.toEtaleDiagram
  let φ := projection D p
  have hs : φ.IsSpecial := isSpecial D p
  have w (d : ⦋n⦌ ⟶ ⦋0⦌) : z ≫ p = U.lift ≫ operators D 0 d := by
    rw [show d = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 from Subsingleton.elim _ _]
    exact h
  let l := Power.lift (operators D 0) p U.lift (fun _ => z) w
  have hl : l ≫ φ.app 0 trivial = U.lift := Power.lift_π _ _ _ _ _
  let V : SpecialHypercover x :=
    ⟨Hypercover.ofSpecial (V := U.cover) hs, l,
      (Category.assoc l (φ.app 0 trivial) (U.cover.π 0 trivial)).symm.trans
        ((congrArg (· ≫ U.cover.π 0 trivial) hl).trans U.over)⟩
  let a : V ⟶ U := ⟨⟨φ⟩, hs, hl⟩
  refine ⟨V, a, proj D p (𝟙 ⦋n⦌), proj_id_p D p, ?_⟩
  let d := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  change (l ≫ operator D p d) ≫ proj D p (𝟙 ⦋n⦌) = z
  rw [Category.assoc, operator_proj]
  exact Power.lift_proj (operators D 0) p U.lift (fun _ => z) w _

end EtaleHomotopy.SpecialHypercover
