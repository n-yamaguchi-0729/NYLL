/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Maps on higher homotopy groups

Use Mathlib's cubical model. Composition of generalized loops with a
pointed map preserves homotopy relative to the boundary and commutes
with concatenation in each coordinate.
-/

@[expose] public section

noncomputable section

open scoped unitInterval Topology Topology.Homotopy

universe u v w

namespace EtaleHomotopy.Higher

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x : X} {y : Y} {z : Z} {N : Type} (f : C(X, Y)) (h : f x = y)

/-- Postcompose a based cube with a pointed continuous map. -/
def mapLoop (p : Ω^ N X x) : Ω^ N Y y :=
  ⟨f.comp p.val, fun z hz ↦ (congrArg f (p.property z hz)).trans h⟩

/-- Postcomposition acts pointwise. -/
theorem mapLoop_apply (p : Ω^ N X x) (z : N → I) :
    mapLoop f h p z = f (p z) := rfl

/-- Postcomposition preserves homotopies relative to the boundary. -/
theorem mapLoop_homotopic {p q : Ω^ N X x} (e : GenLoop.Homotopic p q) :
    GenLoop.Homotopic (mapLoop f h p) (mapLoop f h q) :=
  ⟨e.some.compContinuousMap f⟩

/-- Postcomposition respects cubical concatenation. -/
theorem mapLoop_transAt [DecidableEq N] (i : N) (p q : Ω^ N X x) :
    mapLoop f h (GenLoop.transAt i p q) =
      GenLoop.transAt i (mapLoop f h p) (mapLoop f h q) := by
  ext z
  simp only [mapLoop_apply, GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl

variable (N) [DecidableEq N] [Nonempty N]

/-- The induced homomorphism of homotopy groups in every positive dimension. -/
def map : HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := Quotient.map (mapLoop f h) (fun _ _ e ↦ mapLoop_homotopic f h e)
  map_one' := by
    rw [HomotopyGroup.one_def, HomotopyGroup.one_def]
    exact congrArg Quotient.mk'' (GenLoop.ext (mapLoop f h GenLoop.const)
      GenLoop.const (fun _ ↦ h))
  map_mul' := by
    intro a b
    obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    obtain ⟨q, rfl⟩ := Quotient.exists_rep b
    let i : N := Classical.arbitrary N
    refine Eq.trans (congrArg (Quotient.map (mapLoop f h)
      (fun _ _ e ↦ mapLoop_homotopic f h e)) (HomotopyGroup.mul_spec
        (i := i) (p := p) (q := q))) ?_
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i) (p := mapLoop f h p)
      (q := mapLoop f h q)).symm
    exact congrArg Quotient.mk'' (mapLoop_transAt f h i q p)

/-- The map induced by the identity. -/
theorem map_id (x : X) :
    map N (ContinuousMap.id X) (x := x) rfl = MonoidHom.id _ := by
  ext a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  rfl

/-- The map of a composite is the composite of the induced homomorphisms. -/
theorem map_comp (g : C(Y, Z)) (k : g y = z) :
    map N (g.comp f) ((congrArg g h).trans k) = (map N g k).comp (map N f h) := by
  ext a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  rfl

end EtaleHomotopy.Higher
