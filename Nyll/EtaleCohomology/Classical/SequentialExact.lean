/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Nyll.EtaleCohomology.Classical.SequentialLimit
import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Exactness for towers of finite abelian groups

For a compatible family in the image at each level, the sets of preimages
are a tower of nonempty finite sets. A section gives a compatible lift even
when reduction on the kernels is not surjective.
-/

@[expose] public section

universe u v w

open CategoryTheory Opposite

namespace EtaleCohomology.Classical

private theorem exists_compatible_of_finite {A : ℕ → Type u}
    [∀ r, Finite (A r)] [∀ r, Nonempty (A r)] (p : ∀ r, A (r + 1) → A r) :
    ∃ x : ∀ r, A r, ∀ r, p r (x (r + 1)) = x r := by
  let q : ∀ r, A (r + 1) ⟶ A r := fun r => TypeCat.ofHom (p r)
  let F := Functor.ofOpSequence (X := A) q
  have : ∀ r, Finite (F.obj r) := fun r => inferInstanceAs (Finite (A r.unop))
  have : ∀ r, Nonempty (F.obj r) := fun r => inferInstanceAs (Nonempty (A r.unop))
  obtain ⟨x, hx⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun r => x (op r), fun r => ?_⟩
  have h := hx (homOfLE (Nat.le_add_right r 1)).op
  rw [show F.map (homOfLE (Nat.le_add_right r 1)).op = q r from
    Functor.ofOpSequence_map_homOfLE_succ q r] at h
  exact h

variable {A : ℕ → Type u} {B : ℕ → Type v} {C : ℕ → Type w}
    [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)] [∀ r, AddCommGroup (C r)]
    {p : ∀ r, A (r + 1) →+ A r} {q : ∀ r, B (r + 1) →+ B r}
    {s : ∀ r, C (r + 1) →+ C r}
    (f : ∀ r, A r →+ B r) (hf : ∀ r x, f r (p r x) = q r (f (r + 1) x))

/-- If failure of a predicate descends along the reductions, and the predicate
holds at level `n` on every compatible family, it holds everywhere at some
level at least `n`. No transition map is required to be surjective. -/
theorem exists_level_of_forall_sections [∀ r, Finite (A r)]
    (n : ℕ) (P : ∀ r, A r → Prop)
    (hs : ∀ r, n ≤ r → ∀ x, P r (p r x) → P (r + 1) x)
    (h : ∀ x : sequentialLimit A p, P n (x.val n)) :
    ∃ r, n ≤ r ∧ ∀ x, P r x := by
  by_contra! hno
  let B := fun r => {x : A r // n ≤ r → ¬P r x}
  have : ∀ r, Nonempty (B r) := by
    intro r
    by_cases hr : n ≤ r
    · obtain ⟨x, hx⟩ := hno r hr
      exact ⟨⟨x, fun _ => hx⟩⟩
    · exact ⟨⟨0, fun h' => (hr h').elim⟩⟩
  let t : ∀ r, B (r + 1) → B r := fun r x =>
    ⟨p r x.val, fun hr hx => x.property (Nat.le_succ_of_le hr) (hs r hr x.val hx)⟩
  obtain ⟨x, hx⟩ := exists_compatible_of_finite t
  let y : sequentialLimit A p :=
    ⟨fun r => (x r).val, fun r => congrArg Subtype.val (hx r)⟩
  exact (x n).property le_rfl (h y)

/-- A sequence of homomorphisms commuting with reduction acts on compatible families. -/
def sequentialLimitMap : sequentialLimit A p →+ sequentialLimit B q where
  toFun x := ⟨fun r => f r (x.val r),
    fun r => (hf r (x.val (r + 1))).symm.trans (congrArg (f r) (x.property r))⟩
  map_zero' := Subtype.ext (funext fun r => map_zero (f r))
  map_add' x y := Subtype.ext (funext fun r => map_add (f r) (x.val r) (y.val r))

/-- A compatible family has a compatible lift as soon as each level has a lift.
Only the groups in the source tower need to be finite. -/
theorem mem_range_sequentialLimitMap_iff [∀ r, Finite (A r)] (y : sequentialLimit B q) :
    y ∈ Set.range (sequentialLimitMap f hf) ↔ ∀ r, y.val r ∈ Set.range (f r) := by
  constructor
  · rintro ⟨x, rfl⟩ r
    exact ⟨x.val r, rfl⟩
  intro hy
  let P := fun r => {x : A r // f r x = y.val r}
  have : ∀ r, Nonempty (P r) := fun r => (hy r).elim fun x hx => ⟨⟨x, hx⟩⟩
  let t : ∀ r, P (r + 1) → P r := fun r x => ⟨p r x.val, by
    rw [hf, x.property]
    exact y.property r⟩
  obtain ⟨x, hx⟩ := exists_compatible_of_finite t
  exact ⟨⟨fun r => (x r).val, fun r => congrArg Subtype.val (hx r)⟩,
    Subtype.ext (funext fun r => (x r).property)⟩

/-- Exactness at the middle term passes to the inverse limit. -/
theorem exact_sequentialLimitMap [∀ r, Finite (A r)]
    (g : ∀ r, B r →+ C r) (hg : ∀ r x, g r (q r x) = s r (g (r + 1) x))
    (h : ∀ r, Function.Exact (f r) (g r)) :
    Function.Exact (sequentialLimitMap f hf) (sequentialLimitMap g hg) := by
  intro y
  rw [mem_range_sequentialLimitMap_iff]
  constructor
  · intro hy r
    exact (h r (y.val r)).mp (congrArg (fun z : sequentialLimit C s => z.val r) hy)
  · intro hy
    exact Subtype.ext (funext fun r => (h r (y.val r)).mpr (hy r))

end EtaleCohomology.Classical
