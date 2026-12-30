/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TotalDegeneracy

/-!
# Refinements degenerate on the marked components

For any finite degree bound a pointed hypercover has a special
refinement whose marked components, up to that bound, map into the
totally degenerate simplices of the original hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.SpecialHypercover

variable {X T : Scheme.{u}} {x : T ⟶ X} [IsLocallyNoetherian X]
  (t : T) {U V : SpecialHypercover x} (a : V ⟶ U) (n : ℕ)

/-- The restriction of the map to the marked component has totally
degenerate image. -/
def DegenerateAt : Prop :=
  ∃ r : (V.markedOpen t n : Scheme.{u}) ⟶ U.cover.obj 0 trivial,
    r ≫ U.cover.totalDegeneracy n = (V.markedOpen t n).ι ≫ a.map.down.app n trivial

variable {t a n}

theorem DegenerateAt.firstVertex (h : DegenerateAt t a n) :
    (V.markedOpen t n).ι ≫ a.map.down.app n trivial ≫
        U.cover.firstVertex n ≫ U.cover.totalDegeneracy n =
      (V.markedOpen t n).ι ≫ a.map.down.app n trivial := by
  obtain ⟨r, hr⟩ := h
  rw [← Category.assoc, ← hr, Category.assoc, EtaleDiagram.totalDegeneracy_firstVertex_assoc]

/-- Descend one degree using the first degeneracy and its first face. -/
theorem DegenerateAt.pred (h : DegenerateAt t a (n + 1)) : DegenerateAt t a n := by
  obtain ⟨r, hr⟩ := h
  let s : ⦋n + 1⦌ ⟶ ⦋n⦌ := SimplexCategory.σ 0
  let d : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ 0
  have e : d ≫ s = 𝟙 _ := SimplexCategory.δ_comp_σ_self' (by rfl)
  refine ⟨V.markedOperator t s ≫ r, ?_⟩
  rw [Category.assoc, ← U.cover.totalDegeneracy_map d, ← Category.assoc r,
    hr, Category.assoc, ← a.map.down.naturality d trivial trivial,
    markedOperator_ι_assoc, ← Category.assoc (V.cover.map s trivial trivial),
    ← V.cover.map_comp d s trivial trivial trivial, e, EtaleDiagram.map_id, Category.id_comp]

/-- Total degeneracy in one degree implies the same property below it. -/
theorem DegenerateAt.of_le (h : DegenerateAt t a n) {m : ℕ} (e : m ≤ n) :
    DegenerateAt t a m := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih h.pred

variable (t) [PreconnectedSpace T] (U n)

/-- The lifting argument only prescribes one degree, even when degeneracy
in several degrees is needed. -/
theorem exists_degenerate_refinement :
    ∃ (V : SpecialHypercover x) (a : V ⟶ U), ∀ m, m ≤ n → DegenerateAt t a m := by
  obtain ⟨V, a, r, hr, _⟩ := U.exists_marked_refinement t (n := n)
    (U.cover.totalDegeneracy n) U.lift rfl
  exact ⟨V, a, fun _ e => DegenerateAt.of_le (n := n) ⟨r, hr⟩ e⟩

end EtaleHomotopy.SpecialHypercover
