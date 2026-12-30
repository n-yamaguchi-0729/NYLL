/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Preorder.Chain

/-!
# Simplices on chains of a finite partially ordered set

The support of a simplex presented by a monotone map is a chain. By
enumerating that chain we can replace the presentation by an embedding.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

variable {A : Type*} [PartialOrder A] {m n : ℕ}

/-- Enumerate a nonempty finite chain in increasing order. -/
theorem enumerate [Finite A] {S : Set A} (hs : S.Nonempty) (hc : IsChain (· < ·) S) :
    ∃ (n : ℕ) (e : Fin (n + 1) ↪o A), Set.range e = S := by
  classical
  let : Nonempty S := Set.nonempty_coe_sort.mpr hs
  let : LinearOrder S := hc.linearOrder
  let : Fintype S := Fintype.ofFinite S
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := S))
  let f := Fintype.orderIsoFinOfCardEq S hn
  let e : Fin (n + 1) ↪o A := OrderEmbedding.ofStrictMono (fun i ↦ (f i).val)
    (fun _ _ hij ↦ f.strictMono hij)
  refine ⟨n, e, Set.ext fun a ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact (f i).property
  · intro ha
    exact ⟨f.symm ⟨a, ha⟩, congrArg Subtype.val (f.apply_symm_apply ⟨a, ha⟩)⟩

/-- The support of the image of a simplex under a monotone map forms a chain. -/
theorem chain_map (g : Fin m →o A) (s : StdSimplex ℝ (Fin m)) :
    IsChain (· < ·) ((s.map g).weights.support : Set A) := by
  classical
  rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg s.nonneg,
    Finset.coe_image]
  rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ h
  exact (le_total i j).imp (fun e ↦ lt_of_le_of_ne (g.monotone e) h)
    (fun e ↦ lt_of_le_of_ne (g.monotone e) h.symm)

/-- Lift a distribution to a given parametrization of its support. -/
theorem lift_weights (s : StdSimplex ℝ A) {e : Fin m ↪o A}
    (he : Set.range e = s.weights.support) :
    ∃ t : StdSimplex ℝ (Fin m), t.map e = s := by
  apply (StdSimplex.mem_range_map_iff e s).mpr
  rw [he]
  exact fun _ hx ↦ Finsupp.notMem_support_iff.mp hx

/-- Factor a simplex through an embedding covering its range. -/
theorem factor_orderHom (f : Fin m →o A) (e : Fin n ↪o A)
    (h : ∀ i, f i ∈ Set.range e) : ∃ b : Fin m →o Fin n, e.toOrderHom.comp b = f := by
  choose b hb using h
  have hm : Monotone b := by
    intro i j hij
    rw [← e.le_iff_le, hb i, hb j]
    exact f.monotone hij
  exact ⟨⟨b, hm⟩, OrderHom.ext _ _ (funext hb)⟩

end EtaleHomotopy.Prism
