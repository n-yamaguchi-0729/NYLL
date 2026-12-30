/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Transport
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Invariance under free homotopy equivalences

The forward map preserves the specified points. The homotopy inverse
and its two homotopies need no base point constraints. Boundary traces
of free homotopies supply the required changes of base point.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

universe u v

namespace EtaleHomotopy.Higher

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (N : Type) [DecidableEq N] [Nonempty N]

/-- The maps induced by homotopic maps agree up to the path traced by the base point. -/
theorem map_homotopy [Fintype N] {f g : C(X, Y)} (H : f.Homotopy g) (x : X)
    (a : HomotopyGroup N X x) :
    map N g (x := x) rfl a =
      Collar.transport (H.evalAt x) N (map N f (x := x) rfl a) := by
  obtain ⟨p, rfl⟩ := Quotient.exists_rep a
  refine Quotient.sound (Collar.along_of_homotopy (H.evalAt x)
    (p := mapLoop f (x := x) rfl p) (q := mapLoop g (x := x) rfl p)
    (H.compContinuousMap p.val) ?_)
  intro t z hz
  exact congrArg (fun y ↦ H (t, y)) (p.property z hz)

variable [Finite N]

/-- A freely null deformation of a map to the identity makes its induced
homomorphism bijective, including the displaced base point in the target. -/
theorem bijective_map_of_homotopic_id {f : C(X, X)}
    (h : f.Homotopic (ContinuousMap.id X)) (x : X) :
    Function.Bijective (map N f (x := x) rfl) := by
  let := Fintype.ofFinite N
  obtain ⟨H⟩ := h
  apply ((Collar.transport (H.evalAt x) N).bijective.of_comp_iff' _).mp
  have e : ⇑(map N (ContinuousMap.id X) (x := x) rfl) =
      ⇑(Collar.transport (H.evalAt x) N) ∘ ⇑(map N f (x := x) rfl) :=
    funext (map_homotopy N H x)
  rw [← e, map_id]
  exact Function.bijective_id

/-- A homotopy equivalence induces a bijection on every positive homotopy group. -/
theorem bijective_map_equiv (e : X ≃ₕ Y) (x : X) :
    Function.Bijective (map N e.toFun (x := x) rfl) := by
  let f := map N e.toFun (x := x) rfl
  let g := map N e.invFun (x := e x) rfl
  let f' := map N e.toFun (x := e.invFun (e x)) rfl
  have l : Function.Bijective (g ∘ f) := by
    rw [← MonoidHom.coe_comp]
    exact (map_comp N e.toFun (x := x) rfl e.invFun rfl) ▸
      bijective_map_of_homotopic_id N e.left_inv x
  have r : Function.Bijective (f' ∘ g) := by
    rw [← MonoidHom.coe_comp]
    exact (map_comp N e.invFun (x := e x) rfl e.toFun rfl) ▸
      bijective_map_of_homotopic_id N e.right_inv (e x)
  have hg : Function.Bijective g := ⟨r.injective.of_comp, l.surjective.of_comp⟩
  exact (hg.of_comp_iff' _).mp l

/-- Pointed form, allowing the target point to be specified by an equality. -/
theorem bijective_map_of_equivalence {x : X} {y : Y} (f : C(X, Y)) (h : f x = y)
    (e : X ≃ₕ Y) (he : e.toFun = f) : Function.Bijective (map N f h) := by
  subst f y
  exact bijective_map_equiv N e x

end EtaleHomotopy.Higher
