/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.MatchingOpen
public import Nyll.EtaleHomotopy.Finiteness.Stabilize

/-!
# Boundary conditions in a finite horizontal range

Record the opens already chosen in lower vertical degrees. They cut
out a quasi-compact open of the next matching scheme. The inverse
image of this open contains all degeneracies of the chosen opens
and is stable under horizontal operators.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.BoundedRefinement

open EtaleDiagram

variable {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X} {N : ℕ}

/-- Subsets of all vertical degrees within the given horizontal range. -/
abbrev Family (U : SimplicialHypercover X) (N : ℕ) := ∀ n, Sets U n N

/-- The target locus for the next comparison map. -/
def boundaries (V : Family U N) (n : ℕ) (s : Degree N) :
    Set ((U.row (idx s)).prior n trivial).matching :=
  ((U.row (idx s)).prior n trivial).matchingRegion fun m _ => V m s

/-- All lower faces must already lie in the chosen opens. -/
def allowed (V : Family U N) (n : ℕ) : Sets U n N :=
  fun s => (U.row (idx s)).comparison n trivial ⁻¹' boundaries V n s

/-- Rowwise matching coverage and compatibility through degrees below `n`. -/
structure Valid (V : Family U N) (n : ℕ) : Prop where
  /-- Quasi-compactness at every stage. -/
  compact : ∀ m, m < n → ∀ s, IsCompact (V m s)
  /-- Openness in the original hypercover. -/
  opened : ∀ m, m < n → ∀ s, IsOpen (V m s)
  /-- Compatibility with all operators in the finite horizontal range. -/
  horizontal : ∀ m, m < n → Stable U m (V m)
  /-- Compatibility with the lower vertical operators. -/
  vertical : ∀ {m k : ℕ}, m < n → k < n → ∀ (s : Degree N) (a : ⦋m⦌ ⟶ ⦋k⦌),
    Set.MapsTo ((U.row (idx s)).map a trivial trivial) (V k s) (V m s)
  /-- Each lower matching locus is covered. -/
  covers : ∀ m, m < n → ∀ s, boundaries V m s ⊆
    (U.row (idx s)).comparison m trivial '' V m s

variable {V : Family U N} {n : ℕ}

theorem mem_allowed {s : Degree N} {x : space U n s} :
    x ∈ allowed V n s ↔ ∀ (m : ℕ), m < n → ∀ a : ⦋m⦌ ⟶ ⦋n⦌,
      (U.row (idx s)).map a trivial trivial x ∈ V m s := by
  let A := U.row (idx s)
  change A.comparison n trivial x ∈ (A.prior n trivial).matchingRegion
    (fun m _ => V m s) ↔ _
  refine ((A.prior n trivial).mem_matchingRegion (A := fun m _ => V m s)
    (x := A.comparison n trivial x)).trans ?_
  refine forall_congr' fun m => forall_congr' fun hm => forall_congr' fun a => ?_
  change (A.comparison n trivial ≫ (A.prior n trivial).face a hm) x ∈ V m s ↔ _
  rw [comparison_face]
  rfl

namespace Valid

variable (h : Valid V n)

/-- The restricted diagram below the current vertical degree. -/
def prior (s : Degree N) : ((U.row (idx s)).prior n trivial).OpenPart where
  part m hm := ⟨V m s, h.opened m hm s⟩
  stable a hm hk := h.vertical hm hk s a

include h

theorem compact_boundaries
    (hb : NoetherianLevels X) (s : Degree N) : IsCompact (boundaries V n s) := by
  have := hb (idx s)
  apply (h.prior s).compact_region
  intro m hm
  have := LocallyOfFiniteType.isLocallyNoetherian ((U.row (idx s)).π m trivial)
  exact isNoetherian_open_of_compact ⟨V m s, h.opened m hm s⟩ (h.compact m hm s)

theorem open_allowed (s : Degree N) : IsOpen (allowed V n s) :=
  (h.prior s).region.isOpen.preimage ((U.row (idx s)).comparison n trivial).continuous

theorem stable_allowed : Stable U n (allowed V n) := by
  intro s t a x hx
  apply mem_allowed.mpr
  intro m hm b
  change ((U.map a).app n trivial ≫ (U.row (idx t)).map b trivial trivial) x ∈ V m t
  rw [← (U.map a).naturality]
  exact h.horizontal m hm a (mem_allowed.mp hx m hm b)

theorem mapsTo_allowed {m : ℕ} (hm : m < n) (s : Degree N) (a : ⦋n⦌ ⟶ ⦋m⦌) :
    Set.MapsTo ((U.row (idx s)).map a trivial trivial) (V m s) (allowed V n s) := by
  intro x hx
  apply mem_allowed.mpr
  intro k hk b
  change ((U.row (idx s)).map a trivial trivial ≫ (U.row (idx s)).map b trivial trivial) x ∈ V k s
  rw [← (U.row (idx s)).map_comp]
  exact h.vertical hk hm s _ hx

end Valid

end EtaleHomotopy.BoundedRefinement
