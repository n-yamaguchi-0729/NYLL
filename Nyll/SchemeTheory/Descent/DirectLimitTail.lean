/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Order.DirectedInverseSystem

/-!
# Descent above a specified stage

A tail is cofinal. We keep the same underlying transition maps and give
each vertex the algebra structure coming from the first vertex of the tail.
This allows module descent with coefficients in that vertex.
-/

@[expose] public section

namespace Module.IsDirectLimit

universe u v

/-- The cocone on the upper interval is still a direct limit after changing the base. -/
theorem rebase_tail
    {ι : Type v} [Preorder ι] [IsDirectedOrder ι]
    {R : Type u} [CommRing R] (B : ι → Type u) [∀ j, CommRing (B j)] [∀ j, Algebra R (B j)]
    (t : ∀ j k, j ≤ k → B j →ₐ[R] B k) [DirectedSystem B (fun j k h => t j k h)]
    (S : Type u) [CommRing S] [Algebra R S] (f : ∀ j, B j →ₐ[R] S)
    (comm : ∀ j k (h : j ≤ k), (f k).comp (t j k h) = f j)
    (cover : ∀ x : S, ∃ j y, f j y = x)
    (vanish : ∀ j y, f j y = 0 → ∃ k, ∃ h : j ≤ k, t j k h y = 0)
    (i : ι) [Algebra (B i) S] (base : ∀ b, algebraMap (B i) S b = f i b) :
    let C := fun j : Set.Ici i => B j.val
    let _ : ∀ j : Set.Ici i, Algebra (B i) (C j) :=
      fun j => (t i j.val j.property).toRingHom.toAlgebra
    ∃ (u : ∀ j k : Set.Ici i, j ≤ k → C j →ₐ[B i] C k)
      (v : ∀ j, C j →ₐ[B i] S),
      IsDirectedOrder (Set.Ici i) ∧ DirectedSystem C (fun j k h => u j k h) ∧
      (∀ j y, v j y = f j.val y) ∧
      (∀ j k (h : j ≤ k), (v k).comp (u j k h) = v j) ∧
      (∀ x : S, ∃ j y, v j y = x) ∧
      (∀ j y, v j y = 0 → ∃ k, ∃ h : j ≤ k, u j k h y = 0) := by
  intro C scalar
  have commute {j k : ι} (h : j ≤ k) (y : B j) : f k (t j k h y) = f j y :=
    DFunLike.congr_fun (comm j k h) y
  let u (j k : Set.Ici i) (h : j ≤ k) : C j →ₐ[B i] C k :=
    { (t j.val k.val h).toRingHom with
      commutes' := DirectedSystem.map_map (f := fun j k h => t j k h) j.property h }
  let v (j : Set.Ici i) : C j →ₐ[B i] S :=
    { (f j.val).toRingHom with
      commutes' := fun b => (commute (j := i) (k := j.val) j.property b).trans (base b).symm }
  refine ⟨u, v, ⟨?_⟩, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro j k
    obtain ⟨l, hj, hk⟩ := exists_ge_ge j.val k.val
    exact ⟨⟨l, le_trans j.property hj⟩, hj, hk⟩
  · exact ⟨fun _ x => DirectedSystem.map_self (f := fun j k h => t j k h) x,
      fun _ _ _ h k x => DirectedSystem.map_map (f := fun j k h => t j k h) h k x⟩
  · exact fun j k h => AlgHom.ext (commute (j := j.val) (k := k.val) h)
  · intro x
    obtain ⟨j, y, rfl⟩ := cover x
    obtain ⟨k, hi, hj⟩ := exists_ge_ge i j
    exact ⟨⟨k, hi⟩, t j k hj y, commute hj y⟩
  · intro j y zero
    obtain ⟨k, h, eq⟩ := vanish j.val y zero
    exact ⟨⟨k, le_trans j.property h⟩, h, eq⟩

end Module.IsDirectLimit
