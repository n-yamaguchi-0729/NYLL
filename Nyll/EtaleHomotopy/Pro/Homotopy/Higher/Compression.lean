/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Sequential
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Functor

/-!
# Relative compression and homotopy groups

Compressing one cube fixes its boundary and proves surjectivity.
For injectivity, also fix the two ends of the cylinder while
compressing a homotopy. No requirement is imposed on the base point
besides membership in the old space.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Higher

variable {A B : TopCat.{u}} {i : A ⟶ B} (hi : Function.Injective i)
  {n : ℕ} [NeZero n]

include hi in
/-- Compression of cubes implies surjectivity on the corresponding group. -/
theorem surjective_map_of_cube (h : Compresses (Fin n → I) i) (x : A) :
    Function.Surjective (map (Fin n) i.hom (x := x) rfl) := by
  intro a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, ⟨H⟩⟩ := h p.val (Cube.boundary _) (fun z hz ↦ ⟨x, (p.property z hz).symm⟩)
  have hq (z : Fin n → I) (hz : z ∈ Cube.boundary _) : q z = x := by
    apply hi
    exact (H.apply_one z).symm.trans
      ((ContinuousMap.HomotopyRel.eq_fst H 1 hz).trans (p.property z hz))
  exact ⟨⟦⟨q, hq⟩⟧, Quotient.sound (GenLoop.Homotopic.symm
    (show GenLoop.Homotopic p (mapLoop i.hom (x := x) rfl ⟨q, hq⟩) from ⟨H⟩))⟩

omit [NeZero n] in
include hi in
private theorem compress_homotopy (h : Compresses (I × (Fin n → I)) i)
    {x : A} {p q : Ω^ (Fin n) A x}
    (H : (i.hom.comp p.val).HomotopyRel (i.hom.comp q.val) (Cube.boundary _)) :
    GenLoop.Homotopic p q := by
  let S := {z : I × (Fin n → I) | z.1 = 0 ∨ z.1 = 1 ∨ z.2 ∈ Cube.boundary _}
  have hs (z : I × (Fin n → I)) (hz : z ∈ S) : H z ∈ Set.range i := by
    obtain ⟨t, z⟩ := z
    change t = 0 ∨ t = 1 ∨ z ∈ Cube.boundary _ at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨p z, (H.apply_zero z).symm⟩
    · exact ⟨q z, (H.apply_one z).symm⟩
    · exact ⟨p z, (ContinuousMap.HomotopyRel.eq_fst H t hz).symm⟩
  obtain ⟨g, ⟨G⟩⟩ := h H.toHomotopy.toContinuousMap S hs
  have e (z : I × (Fin n → I)) (hz : z ∈ S) : i (g z) = H z :=
    (G.apply_one z).symm.trans (ContinuousMap.HomotopyRel.eq_fst G 1 hz)
  exact ⟨{
    toContinuousMap := g
    map_zero_left := fun z ↦ hi ((e (0, z) (Or.inl rfl)).trans (H.apply_zero z))
    map_one_left := fun z ↦ hi ((e (1, z) (Or.inr (Or.inl rfl))).trans (H.apply_one z))
    prop' := fun t z hz ↦ hi ((e (t, z) (Or.inr (Or.inr hz))).trans
      (ContinuousMap.HomotopyRel.eq_fst H t hz)) }⟩

include hi in
/-- Compression of cylinders implies injectivity on the corresponding group. -/
theorem injective_map_of_cylinder (h : Compresses (I × (Fin n → I)) i) (x : A) :
    Function.Injective (map (Fin n) i.hom (x := x) rfl) := by
  intro a b e
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  obtain ⟨q, rfl⟩ := Quotient.exists_rep b
  have ht : GenLoop.Homotopic (mapLoop i.hom (x := x) rfl p)
      (mapLoop i.hom (x := x) rfl q) := Quotient.exact e
  exact Quotient.sound (compress_homotopy hi h (p := p) (q := q) ht.some)

end EtaleHomotopy.Higher
