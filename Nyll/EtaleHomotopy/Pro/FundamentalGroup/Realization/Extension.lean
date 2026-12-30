/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Sectors
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Gauge

/-!
# Extending a cocycle from the small singular simplices

A path is subdivided until every edge lies in a member of the open
cover. Products of the small transports stabilize. The identity on
the six sectors of a triangle then gives the cocycle identity for
the stabilized transports.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u v w

namespace EtaleHomotopy.Subdivision

variable {G : Type v} [Group G] {X : TopCat.{u}} {I : Type w} (U : I → Set X)
  (c : EdgeCocycle G (smallSimplices U).toSSet)

/-- Initial labels on all edges, using the given label on each small edge. -/
def initialValue (e : TopCat.toSSet.obj X _⦋1⦌) : G := by
  classical
  exact if h : e ∈ (smallSimplices U).obj _ then c.c ⟨e, h⟩ else 1

/-- Initial labels on small edges are prescribed. -/
theorem initialValue_small (e : TopCat.toSSet.obj X _⦋1⦌)
    (h : e ∈ (smallSimplices U).obj _) :
    initialValue U c e = c.c ⟨e, h⟩ := dite_eq_left h

/-- The initial labels are flat on every small triangle. -/
theorem initialValue_flat (t : TopCat.toSSet.obj X _⦋2⦌)
    (h : t ∈ (smallSimplices U).obj _) : FlatAt (initialValue U c) t := by
  unfold FlatAt
  have e (i : Fin 3) := initialValue_small U c _ (restrict_mem_smallSimplices U h (face i))
  rw [e, e, e]
  exact c.cocycle ⟨t, h⟩

/-- Transport obtained by splitting the edge `n` times. -/
def transport (n : ℕ) : TopCat.toSSet.obj X _⦋1⦌ → G :=
  Nat.rec (motive := fun _ ↦ TopCat.toSSet.obj X _⦋1⦌ → G) (initialValue U c)
    (fun _ p e ↦ p (restrict e (half 0)) * (p (restrict e (half 1)))⁻¹) n

/-- Each additional subdivision replaces the edge by its two halves. -/
theorem transport_succ (n : ℕ) (e : TopCat.toSSet.obj X _⦋1⦌) :
    transport U c (n + 1) e =
      transport U c n (restrict e (half 0)) * (transport U c n (restrict e (half 1)))⁻¹ := rfl

/-- Subdivision does not change the prescribed transport on a small edge. -/
theorem transport_small (e : TopCat.toSSet.obj X _⦋1⦌)
    (h : e ∈ (smallSimplices U).obj _) (n : ℕ) : transport U c n e = initialValue U c e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [transport_succ, ih _ (restrict_mem_smallSimplices U h (half 0)),
      ih _ (restrict_mem_smallSimplices U h (half 1))]
    exact (flat_half _ _ (initialValue_flat U c _ (restrict_mem_smallSimplices U h _))).symm

variable (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i)

include ho hc in
/-- On each edge the finite products eventually stabilize. -/
theorem transport_stable (e : TopCat.toSSet.obj X _⦋1⦌) :
    ∃ N, ∀ n ≥ N, transport U c n e = transport U c N e := by
  refine induction_pieces U ho hc
    (fun a ↦ ∃ N, ∀ n ≥ N, transport U c n a = transport U c N a) ?_ ?_ e
  · exact fun a h ↦ ⟨0, fun n _ ↦ transport_small U c a h n⟩
  · intro a ih
    obtain ⟨p, hp⟩ := ih _ (piece_half 0)
    obtain ⟨q, hq⟩ := ih _ (piece_half 1)
    refine ⟨max p q + 1, ?_⟩
    rintro (_ | n) hn
    · omega
    · rw [transport_succ, transport_succ, hp n (by omega), hp (max p q) (by omega),
        hq n (by omega), hq (max p q) (by omega)]

/-- The eventual transport on an arbitrary singular edge. -/
def stableValue (e : TopCat.toSSet.obj X _⦋1⦌) : G :=
  transport U c (transport_stable U c ho hc e).choose e

/-- Stabilized transport on a small edge recovers its prescribed value. -/
theorem stableValue_small (e : TopCat.toSSet.obj X _⦋1⦌)
    (h : e ∈ (smallSimplices U).obj _) :
    stableValue U c ho hc e = c.c ⟨e, h⟩ :=
  (transport_small U c e h _).trans (initialValue_small U c e h)

/-- Splitting an edge computes its stabilized transport through its midpoint. -/
theorem stableValue_split (e : TopCat.toSSet.obj X _⦋1⦌) :
    stableValue U c ho hc e = stableValue U c ho hc (restrict e (half 0)) *
      (stableValue U c ho hc (restrict e (half 1)))⁻¹ := by
  let d a := (transport_stable U c ho hc a).choose
  have h (a) (n) (hn : d a ≤ n) : transport U c n a = stableValue U c ho hc a :=
    (transport_stable U c ho hc a).choose_spec n hn
  let m := d e + d (restrict e (half 0)) + d (restrict e (half 1))
  rw [← h e (m + 1) (by dsimp only [m]; omega), transport_succ,
    h _ m (by dsimp only [m]; omega), h _ m (by dsimp only [m]; omega)]

/-- Extend the small transport system to the full singular simplicial set. -/
def extend : EdgeCocycle G (TopCat.toSSet.obj X) where
  c := stableValue U c ho hc
  cocycle := by
    refine induction_pieces U ho hc (FlatAt (stableValue U c ho hc)) ?_ ?_
    · intro t h
      unfold FlatAt
      have a (i : Fin 3) := stableValue_small U c ho hc _
        (restrict_mem_smallSimplices U h (face i))
      rw [a, a, a]
      exact c.cocycle ⟨t, h⟩
    · exact fun t ih ↦ flat_sectors _ (stableValue_split U c ho hc) t
        (fun k i ↦ ih _ (piece_sector k i))

/-- Restriction of the extended cocycle is exactly the original cocycle. -/
theorem extend_pullback : (extend U c ho hc).pullback (smallSimplices U).ι = c :=
  EdgeCocycle.ext (funext fun e ↦ stableValue_small U c ho hc e.val e.property)

end EtaleHomotopy.Subdivision
