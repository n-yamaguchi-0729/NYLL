/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeRepresentation
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.FundamentalGroupoid

/-!
# A cocycle recording the entire fundamental groupoid

For a connected Kan complex, the inverse equivalence to the inclusion
of a chosen base vertex assigns a label to every edge. Fullness supplies
an edge with any given endpoints and label. Faithfulness detects exactly
the triangular boundaries that can be filled.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet SSet.FundamentalGroupoid
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Whitehead

variable {K : SSet.{u}} {G : Type v} [Group G]

/-- Record each edge using the equivalence with loops at the base vertex. -/
def fundamentalCocycle [K.IsPreconnected] (x : K _⦋0⦌) : EdgeCocycle (fundamentalGroup x) K :=
  EdgeCocycle.ofMonodromy (includeBaseVertex x).asEquivalence.inverse

instance [K.IsPreconnected] (x : K _⦋0⦌) : (fundamentalCocycle x).monodromy.Full := by
  rw [fundamentalCocycle, EdgeCocycle.monodromy_ofMonodromy]
  infer_instance

instance [K.IsPreconnected] (x : K _⦋0⦌) : (fundamentalCocycle x).monodromy.Faithful := by
  rw [fundamentalCocycle, EdgeCocycle.monodromy_ofMonodromy]
  infer_instance

variable [KanComplex K] (c : EdgeCocycle G K)

/-- Realize a label between any two given vertices by one edge. -/
theorem exists_edge_with_label [c.monodromy.Full] (x y : K _⦋0⦌) (a : G) :
    ∃ e : K.Edge x y, c.c e.edge = a := by
  obtain ⟨p, hp⟩ := c.monodromy.map_surjective (X := .mk x) (Y := .mk y) a
  obtain ⟨e, rfl⟩ := homMk_surjective p
  exact ⟨e, (c.monodromy_homMk e).symm.trans hp⟩

/-- A compatible triangle of labels for a faithful monodromy functor
supplies a filler for the specified three edges. -/
theorem exists_triangle_with_labels [c.monodromy.Faithful] {x y z : K _⦋0⦌}
    (e : K.Edge x y) (f : K.Edge y z) (g : K.Edge x z)
    (h : c.c g.edge = c.c f.edge * c.c e.edge) : Nonempty (e.CompStruct f g) := by
  apply homMk_comp_iff.mp
  apply c.monodromy.map_injective
  rw [Functor.map_comp, c.monodromy_homMk, c.monodromy_homMk, c.monodromy_homMk]
  exact h.symm

end EtaleHomotopy.Whitehead
