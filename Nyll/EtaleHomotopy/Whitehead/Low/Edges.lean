/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.Attachment
public import Nyll.EtaleHomotopy.Whitehead.Low.EdgeModel

/-!
# Extending labels over relative edges

All added nondegenerate edges can be chosen independently. The identity
label on degenerate edges then gives compatibility everywhere outside
the original source.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u v

namespace EtaleHomotopy.Whitehead

variable {A B K : SSet.{u}} {i : A ⟶ B} {G : Type v} [Group G]

private theorem degenerate_label (c : EdgeCocycle G B) (e : B _⦋1⦌)
    (he : e ∈ B.degenerate 1) : c.c e = 1 := by
  rw [SSet.degenerate_eq_iUnion_range_σ] at he
  obtain ⟨j, x, rfl⟩ := Set.mem_iUnion.mp he
  fin_cases j
  exact c.degenerate x

/-- The added edges can realize prescribed labels, fixing all their endpoints. -/
theorem exists_attach_edges [KanComplex K] (c : EdgeCocycle G K) [c.monodromy.Full]
    (b : EdgeCocycle G B) (g : (skeletonOfMono i 1 : SSet) ⟶ K) :
    ∃ h : (skeletonOfMono i 2 : SSet) ⟶ K, r i 1 ≫ h = g ∧
      ∀ e : B _⦋1⦌, e ∉ Set.range (i.app _) →
        c.c (h.app _ (skeletonSimplex i e)) = b.c e := by
  let v (a : Cell i 1) (j : Fin 2) := g.app _ (skeletonSimplex i (B.δ j a.simplex))
  choose p hp using fun a : Cell i 1 ↦ exists_edge_with_label c (v a 1) (v a 0) (b.c a.simplex)
  have hp' (a : Cell i 1) (j : Fin 2) : K.δ j (p a).edge = v a j := by
    fin_cases j
    · exact (p a).tgt_eq
    · exact (p a).src_eq
  obtain ⟨h, hg, ha⟩ := exists_attach_faces (d := 0) g (fun a ↦ (p a).edge) hp'
  refine ⟨h, hg, fun e he ↦ ?_⟩
  by_cases hn : e ∈ B.nonDegenerate 1
  · let a : Cell i 1 := ⟨e, hn, he⟩
    exact (congrArg c.c (ha a)).trans (hp a)
  · have hd := (B.mem_degenerate_iff_notMem_nonDegenerate e).mpr hn
    have hd' : skeletonSimplex i e ∈ (skeletonOfMono i 2 : SSet).degenerate 1 :=
      (Subcomplex.mem_degenerate_iff _ _).mpr hd
    exact (degenerate_label (c.pullback h) _ hd').trans (degenerate_label b e hd).symm

end EtaleHomotopy.Whitehead
