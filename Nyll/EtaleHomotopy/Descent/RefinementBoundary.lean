/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementPower

/-!
# Boundary conditions for a refinement in one degree

A matching family prescribes the lift of every `n`-simplex factoring
through a proper face. The prescriptions agree on overlaps because
the matching family gives a simplicial map from the entire boundary.
For the remaining simplices one may choose lifts independently.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LevelRefinement

variable {X T S : Scheme.{u}} (U : EtaleDiagram X allDegrees) {n m : ℕ}
  (p : T ⟶ U.obj n trivial) [Etale p]
  (b : S ⟶ ((diagram U p).prior m trivial).matching)

/-- The lift dictated by a matching family on a boundary simplex. -/
def boundaryLift (z : (∂Δ[m] : SSet.{u}) _⦋n⦌) : S ⟶ T :=
  ((diagram U p).boundaryMap b |>.app (op ⦋n⦌) z).val ≫ proj U p (𝟙 ⦋n⦌)

/-- Compute a boundary lift using any factorization through lower degree. -/
theorem boundaryLift_map {k : ℕ} (c : ⦋n⦌ ⟶ ⦋k⦌) (d : ⦋k⦌ ⟶ ⦋m⦌) (hk : k < m) :
    boundaryLift U p b ((∂Δ[m] : SSet).map c.op (boundarySimplex d hk)) =
      (b ≫ ((diagram U p).prior m trivial).face d hk) ≫ proj U p c := by
  unfold boundaryLift
  rw [← EtaleDiagram.section_naturality _ ((diagram U p).boundaryMap b) c,
    EtaleDiagram.boundaryMap_app]
  let x : S ⟶ obj U p k := b ≫ ((diagram U p).prior m trivial).face d hk
  exact (Category.assoc x (operator U p c) (proj U p (𝟙 ⦋n⦌))).trans
    (congrArg (x ≫ ·) ((operator_proj U p c (𝟙 ⦋n⦌)).trans
      (congrArg (proj U p) (Category.id_comp c))))

/-- The prescription is independent of which proper face contains the simplex. -/
theorem face_proj_eq {k l : ℕ} (c : ⦋n⦌ ⟶ ⦋k⦌) (d : ⦋k⦌ ⟶ ⦋m⦌) (hk : k < m)
    (c' : ⦋n⦌ ⟶ ⦋l⦌) (d' : ⦋l⦌ ⟶ ⦋m⦌) (hl : l < m) (e : c ≫ d = c' ≫ d') :
    (b ≫ ((diagram U p).prior m trivial).face d hk) ≫ proj U p c =
      (b ≫ ((diagram U p).prior m trivial).face d' hl) ≫ proj U p c' := by
  rw [← boundaryLift_map, ← boundaryLift_map]
  apply congrArg (boundaryLift U p b)
  apply Subtype.ext
  exact congrArg SSet.stdSimplex.objEquiv.symm e

variable (y : S ⟶ U.obj m trivial)
  (e : b ≫ ((projection U p).prior m trivial).matchingMap = y ≫ U.comparison m trivial)

include e in
/-- The underlying simplex of a prescribed face agrees with the given simplex. -/
theorem face_forget {k : ℕ} (d : ⦋k⦌ ⟶ ⦋m⦌) (hk : k < m) :
    (b ≫ ((diagram U p).prior m trivial).face d hk) ≫ forget U p k =
      y ≫ U.map d trivial trivial := by
  have he := congrArg (· ≫ (U.prior m trivial).face d hk) e
  rw [Category.assoc, EtaleDiagram.Hom.matchingMap_face, ← Category.assoc, Category.assoc y,
    EtaleDiagram.comparison_face] at he
  exact he

variable {P : PointFamily.{u}} {i : P.ι} [Surjective p]

/-- The choice of one coordinate with all its boundary conditions. -/
theorem exists_coordinate (b : P.spec i ⟶ ((diagram U p).prior m trivial).matching)
    (y : P.spec i ⟶ U.obj m trivial)
    (e : b ≫ ((projection U p).prior m trivial).matchingMap = y ≫ U.comparison m trivial)
    (a : ⦋n⦌ ⟶ ⦋m⦌) :
    ∃ t : P.spec i ⟶ T, t ≫ p = y ≫ U.map a trivial trivial ∧
      ∀ (k : ℕ) (hk : k < m) (c : ⦋n⦌ ⟶ ⦋k⦌) (d : ⦋k⦌ ⟶ ⦋m⦌), c ≫ d = a →
        t = (b ≫ ((diagram U p).prior m trivial).face d hk) ≫ proj U p c := by
  by_cases h : ∃ (k : ℕ) (_ : k < m) (c : ⦋n⦌ ⟶ ⦋k⦌) (d : ⦋k⦌ ⟶ ⦋m⦌), c ≫ d = a
  · obtain ⟨k, hk, c, d, rfl⟩ := h
    refine ⟨(b ≫ ((diagram U p).prior m trivial).face d hk) ≫ proj U p c, ?_,
      fun _ hl c' d' eq ↦ face_proj_eq U p b c d hk c' d' hl eq.symm⟩
    erw [Category.assoc, proj_p, ← Category.assoc, face_forget U p b y e,
      Category.assoc, U.map_comp c d trivial trivial trivial]
  · obtain ⟨t, ht⟩ := exists_geometric_lift p (y ≫ U.map a trivial trivial)
    exact ⟨t, ht, fun k hk c d eq ↦ (h ⟨k, hk, c, d, eq⟩).elim⟩

end EtaleHomotopy.LevelRefinement
