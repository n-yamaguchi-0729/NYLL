/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.LinearDisjoint

/-!
# Sequences of linearly disjoint extensions

At each step it suffices to have an extension linearly disjoint from a
prescribed finite extension. Auxiliary witnesses may be chosen distinct.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- A sequence of linearly disjoint extensions with distinct witnesses
can be chosen recursively by adjoining the previously chosen extensions. -/
theorem exists_linearlyDisjoint_sequence_with_witnesses
    (E : IntermediateField K Ω) [FiniteDimensional K E] {α : Type*}
    (P : ℕ → α → IntermediateField K Ω → Prop)
    (h : ∀ n (F : IntermediateField K Ω) [FiniteDimensional K F] (s : Finset α),
      ∃ a ∉ s, ∃ L : IntermediateField K Ω,
        FiniteDimensional K L ∧ P n a L ∧ L.LinearDisjoint F) :
    ∃ (a : ℕ → α) (L : ℕ → IntermediateField K Ω), Function.Injective a ∧
      ∀ n, FiniteDimensional K (L n) ∧ P n (a n) (L n) ∧
        (L n).LinearDisjoint ↥(E ⊔ ⨆ j < n, L j) := by
  classical
  let S := {F : IntermediateField K Ω // FiniteDimensional K F} × Finset α
  have step (n : ℕ) (s : S) :
      ∃ a : α, ∃ L : IntermediateField K Ω, a ∉ s.2 ∧ FiniteDimensional K L ∧
        P n a L ∧ L.LinearDisjoint s.1.val := by
    have := s.1.property
    obtain ⟨a, ha, L, hL⟩ := h n s.1.val s.2
    exact ⟨a, L, ha, hL⟩
  choose a L hs using step
  let next (n : ℕ) (s : S) : S := by
    have := s.1.property
    have := (hs n s).2.1
    exact (⟨s.1.val ⊔ L n s, inferInstance⟩, insert (a n s) s.2)
  let t : ℕ → S := Nat.rec (motive := fun _ => S) (⟨E, inferInstance⟩, ∅) next
  have hm : Monotone (fun n => (t n).1.val) :=
    monotone_nat_of_le_succ fun n => show (t n).1.val ≤ (t n).1.val ⊔ L n (t n) from le_sup_left
  have ht : Monotone (fun n => (t n).2) :=
    monotone_nat_of_le_succ fun n => Finset.subset_insert _ _
  have hne {m n : ℕ} (hmn : m < n) : a m (t m) ≠ a n (t n) := by
    intro he
    apply (hs n (t n)).1
    rw [← he]
    exact ht hmn (show a m (t m) ∈ (t (m + 1)).2 from Finset.mem_insert_self _ _)
  refine ⟨fun n => a n (t n), fun n => L n (t n), ?_, fun n =>
    ⟨(hs n (t n)).2.1, (hs n (t n)).2.2.1, (hs n (t n)).2.2.2.of_le_right ?_⟩⟩
  · intro m n hmn
    exact le_antisymm (le_of_not_gt fun h => hne h hmn.symm)
      (le_of_not_gt fun h => hne h hmn)
  · refine sup_le (hm (Nat.zero_le n)) (iSup_le fun j => iSup_le fun hj => ?_)
    exact le_trans (show L j (t j) ≤ (t (j + 1)).1.val from le_sup_right) (hm hj)

/-- Extensions can be chosen linearly disjoint from the whole compositum of
the initial extension and all preceding terms. -/
theorem exists_linearlyDisjoint_sequence (E : IntermediateField K Ω)
    [FiniteDimensional K E] (P : ℕ → IntermediateField K Ω → Prop)
    (h : ∀ n (F : IntermediateField K Ω) [FiniteDimensional K F],
      ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ P n L ∧ L.LinearDisjoint F) :
    ∃ L : ℕ → IntermediateField K Ω, ∀ n,
      FiniteDimensional K (L n) ∧ P n (L n) ∧
        (L n).LinearDisjoint ↥(E ⊔ ⨆ j < n, L j) := by
  have hs (n : ℕ) (F : IntermediateField K Ω) [FiniteDimensional K F] (s : Finset ℕ) :
      ∃ a ∉ s, ∃ L : IntermediateField K Ω,
        FiniteDimensional K L ∧ P n L ∧ L.LinearDisjoint F := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset s
    exact ⟨a, ha, h n F⟩
  obtain ⟨_, L, _, hL⟩ := exists_linearlyDisjoint_sequence_with_witnesses E
    (fun n (_ : ℕ) L => P n L) hs
  exact ⟨L, hL⟩

end HilbertianFields
