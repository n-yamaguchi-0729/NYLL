/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Extension
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Descent
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.TwoSets

/-!
# Small singular simplices detect all edge transport

For every open cover, restriction to the small singular simplices
induces a bijection of multiplicative cocycles and of the changes of
frame between them. The proof uses barycentric subdivision of paths
and triangles and works with any discrete group.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite
open scoped Simplicial

universe u v w

namespace EtaleHomotopy.Subdivision

variable {G : Type v} [Group G] {X : TopCat.{u}} {I : Type w} (U : I → Set X)
  (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)

include hc in
/-- Every vertex is a small simplex. -/
theorem bijective_small_vertices :
    Function.Bijective ((smallSimplices U).ι.app (op ⦋0⦌)) := by
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hc (TopCat.toSSetObjEquiv X _ x (.single 0))
  refine ⟨⟨x, (mem_smallSimplices U x).mpr ⟨i, ?_⟩⟩, rfl⟩
  intro t
  rw [@Subsingleton.elim (StdSimplex ℝ (Fin 1)) _ t (.single 0)]
  exact hi

/-- Transport on any edge can be computed by subdivision at its midpoint. -/
theorem cocycle_split (c : EdgeCocycle G (TopCat.toSSet.obj X))
    (e : TopCat.toSSet.obj X _⦋1⦌) :
    c.c e = c.c (restrict e (half 0)) * (c.c (restrict e (half 1)))⁻¹ :=
  flat_half c.c e (c.cocycle (restrict e
    ((ConvexSpace.AffineMap.id (Simplex 1)).cone StdSimplex.barycenter)))

include ho hc

/-- Restriction to the small simplices detects equality of the edge labels. -/
theorem injective_restriction :
    Function.Injective (fun c : EdgeCocycle G (TopCat.toSSet.obj X) ↦
      c.pullback (smallSimplices U).ι) := by
  intro c d h
  apply EdgeCocycle.ext
  funext e
  refine induction_pieces U ho hc (fun a ↦ c.c a = d.c a) ?_ ?_ e
  · exact fun a ha ↦ congrArg (fun b : EdgeCocycle G (smallSimplices U).toSSet ↦ b.c ⟨a, ha⟩) h
  · intro a ih
    rw [cocycle_split c a, cocycle_split d a, ih _ (piece_half 0), ih _ (piece_half 1)]

/-- Restriction to the small singular simplices gives a bijection of edge cocycles. -/
theorem bijective_restriction :
    Function.Bijective (fun c : EdgeCocycle G (TopCat.toSSet.obj X) ↦
      c.pullback (smallSimplices U).ι) :=
  ⟨injective_restriction U ho hc, fun c ↦ ⟨extend U c ho hc, extend_pullback U c ho hc⟩⟩

/-- Every change of frame on the small edges extends uniquely. -/
theorem small_comparison : EdgeCocycle.Comparison G (smallSimplices U).ι :=
  EdgeCocycle.comparison_of_bijective _ (bijective_small_vertices U hc)
    (bijective_restriction U ho hc)

omit ho hc in
/-- The comparison for a cover by two open subspaces. -/
theorem twoSets_comparison (V W : Set X) (hV : IsOpen V) (hW : IsOpen W)
    (h : ∀ x, x ∈ V ∨ x ∈ W) : EdgeCocycle.Comparison G (Excision.twoSets V W).ι :=
  small_comparison (fun i : Bool ↦ cond i V W) (by
    rintro (_ | _)
    · exact hW
    · exact hV)
    (fun x ↦ (h x).elim (fun hx ↦ ⟨true, hx⟩) (fun hx ↦ ⟨false, hx⟩))

end EtaleHomotopy.Subdivision
