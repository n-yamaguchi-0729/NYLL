/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Cells
public import Nyll.EtaleHomotopy.Hypercover.Sections
public import Nyll.EtaleHomotopy.Hypercover.MatchingMap
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Matching families as maps from a simplicial boundary

For any test scheme the lower-dimensional simplices determine a map from
the boundary. In particular an étale hypercover fills the boundaries of
simplicial sets obtained by evaluating at geometric points.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {n : ℕ}

/-- A simplex of smaller dimension belongs to the boundary. -/
def boundarySimplex {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (h : m < n) :
    (∂Δ[n] : SSet.{u}) _⦋m⦌ :=
  ⟨SSet.stdSimplex.objEquiv.symm a, by rw [SSet.boundary_obj_eq_univ m n h]; exact Set.mem_univ _⟩

/-- Simplicial maps on the boundary agree if they agree in all smaller degrees. -/
theorem boundary_hom_ext {K : SSet.{u}} {v w : (∂Δ[n] : SSet) ⟶ K}
    (h : ∀ {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n),
      v.app (op ⦋m⦌) (boundarySimplex a hm) = w.app (op ⦋m⦌) (boundarySimplex a hm)) :
    v = w := by
  apply Cells.hom_ext
  intro x
  have hx := (∂Δ[n] : SSet.{u}).dim_lt_of_nonDegenerate ⟨x.simplex, x.nonDegenerate⟩ n
  exact h (SSet.stdSimplex.objEquiv x.simplex.val) hx

namespace EtaleDiagram

variable {X S : Scheme.{u}} {U : EtaleDiagram X allDegrees} {p : S ⟶ X}

/-- Restriction of a simplicial boundary to the matching diagram. -/
def sectionBoundary (v : (∂Δ[n] : SSet) ⟶ U.sections p) :
    (U.prior n trivial).Boundary p where
  app {m} a hm := (v.app (op ⦋m⦌) (boundarySimplex a hm)).val
  w a hm := (v.app _ (boundarySimplex a hm)).property
  naturality a b _ hm := section_naturality p v a (boundarySimplex b hm)

variable (U) (b : S ⟶ (U.prior n trivial).matching)

/-- The section of a matching object on a smaller simplex. -/
def matchingSection (m : ℕ) (hm : m < n) (z : (∂Δ[n] : SSet.{u}) _⦋m⦌) :
    U.sections (b ≫ (U.prior n trivial).matchingπ) _⦋m⦌ :=
  ⟨b ≫ (U.prior n trivial).face (SSet.stdSimplex.objEquiv z.val) hm,
    (Category.assoc b ((U.prior n trivial).face (SSet.stdSimplex.objEquiv z.val) hm)
      ((U.prior n trivial).π m hm)).trans
        (congrArg (b ≫ ·) ((U.prior n trivial).face_π (SSet.stdSimplex.objEquiv z.val) hm))⟩

theorem matchingSection_map {l m : ℕ} (a : ⦋l⦌ ⟶ ⦋m⦌)
    (hl : l < n) (hm : m < n) (z : (∂Δ[n] : SSet.{u}) _⦋m⦌) :
    (U.sections (b ≫ (U.prior n trivial).matchingπ)).map a.op (U.matchingSection b m hm z) =
      U.matchingSection b l hl ((∂Δ[n] : SSet).map a.op z) := by
  apply Subtype.ext
  let c := SSet.stdSimplex.objEquiv z.val
  exact (Category.assoc b ((U.prior n trivial).face c hm)
    ((U.prior n trivial).map a hl hm)).trans
      (congrArg (b ≫ ·) ((U.prior n trivial).face_map a c hl hm))

/-- A matching family determines a map from the entire simplicial boundary. -/
def boundaryMap :
    (∂Δ[n] : SSet) ⟶ U.sections (b ≫ (U.prior n trivial).matchingπ) :=
  Cells.ofTruncation (U.matchingSection b) (U.matchingSection_map b)

/-- The map from a matching family agrees with every prescribed face. -/
theorem boundaryMap_app {m : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (hm : m < n) :
    ((U.boundaryMap b).app (op ⦋m⦌) (boundarySimplex a hm)).val =
      b ≫ (U.prior n trivial).face a hm := by
  rw [boundaryMap, Cells.ofTruncation_app _ _ m hm]
  rfl

end EtaleDiagram

end EtaleHomotopy
