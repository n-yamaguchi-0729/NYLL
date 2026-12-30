/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Data.Fintype.Order

/-!
# A degreewise finite simplicial set with an unbounded covering

Binary words form a degreewise finite simplicial set. The simplicial
set of monotone natural number words maps onto it by parity, since a
word `x` has a monotone lift `i ↦ 2i + xᵢ`. Every lift of the alternating
word of length `n + 1` has last entry at least `n`. Consequently no
simplicial refinement covering all words can have finitely many vertices.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Parity

/-- The simplicial set of binary words, with operators given by precomposition. -/
def binary : SSet.{u} where
  obj n := ULift.{u} (Fin (n.unop.len + 1) → Fin 2)
  map f := TypeCat.ofHom fun x => ⟨x.down ∘ f.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (n : SimplexCategoryᵒᵖ) : Finite (binary.{u}.obj n) :=
  inferInstanceAs (Finite (ULift.{u} (Fin (n.unop.len + 1) → Fin 2)))

/-- The simplicial set of nondecreasing words of natural numbers. -/
def words : SSet.{u} where
  obj n := ULift.{u} (Fin (n.unop.len + 1) →o ℕ)
  map f := TypeCat.ofHom fun x => ⟨x.down.comp f.unop.toOrderHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Reduction of a monotone word modulo two. -/
def parity : words.{u} ⟶ binary.{u} where
  app _ := TypeCat.ofHom fun x => ⟨fun i => ⟨x.down i % 2, Nat.mod_lt _ (by decide)⟩⟩
  naturality _ _ _ := rfl

theorem surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective (parity.{u}.app n) := by
  intro x
  let y : Fin (n.unop.len + 1) →o ℕ :=
    { toFun i := 2 * i.val + (x.down i).val
      monotone' := by
        intro i j h
        obtain rfl | h' := h.eq_or_lt
        · exact le_rfl
        · change 2 * i.val + (x.down i).val ≤ 2 * j.val + (x.down j).val
          omega }
  refine ⟨ULift.up y, ?_⟩
  apply ULift.ext
  funext i
  apply Fin.ext
  change (2 * i.val + (x.down i).val) % 2 = (x.down i).val
  omega

/-- The alternating binary word of length `n + 1`. -/
def alternating (n : ℕ) : binary.{u} _⦋n⦌ := ⟨fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩⟩

/-- A vertex of the covering simplicial set is a natural number. -/
def height (x : words.{u} _⦋0⦌) : ℕ := x.down 0

/-- The operator selecting the last vertex of an `n`-simplex. -/
def last (n : ℕ) : op ⦋n⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op

/-- A lift of the alternating word has strictly increasing entries. -/
theorem lower_bound (n : ℕ) (w : words.{u} _⦋n⦌) (h : parity.app _ w = alternating n) :
    n ≤ height (words.map (last n) w) := by
  have he (i : Fin (n + 1)) : w.down i % 2 = i.val % 2 :=
    congrArg (fun x : binary _⦋n⦌ => (x.down i).val) h
  have hb (k : ℕ) (hk : k < n + 1) : k ≤ w.down ⟨k, hk⟩ := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      let i : Fin (n + 1) := ⟨k, by omega⟩
      let j : Fin (n + 1) := ⟨k + 1, hk⟩
      have h₁ : k ≤ w.down i := ih i.isLt
      have h₂ : w.down i ≤ w.down j := w.down.monotone (show i ≤ j from Nat.le_succ _)
      have h₃ : w.down i % 2 = k % 2 := he i
      have h₄ : w.down j % 2 = (k + 1) % 2 := he j
      change k + 1 ≤ w.down j
      omega
  exact hb n (Nat.lt_succ_self _)

/-- Levelwise surjectivity after factoring through the parity map forces unbounded vertices. -/
theorem unbounded_vertices {V : SSet.{u}} (f : V ⟶ words)
    (h : ∀ s, Function.Surjective ((f ≫ parity).app s)) (n : ℕ) :
    ∃ v : V _⦋0⦌, n ≤ height (f.app _ v) := by
  obtain ⟨x, hx⟩ := h (op ⦋n⦌) (alternating n)
  refine ⟨V.map (last n) x, ?_⟩
  have e : f.app _ (V.map (last n) x) = words.map (last n) (f.app _ x) :=
    ConcreteCategory.congr_hom (f.naturality (last n)) x
  rw [e]
  exact lower_bound n _ hx

/-- No finite-vertex simplicial set over the words still covers all binary words. -/
theorem not_finite_vertices {V : SSet.{u}} (f : V ⟶ words)
    (h : ∀ s, Function.Surjective ((f ≫ parity).app s)) : ¬ Finite (V _⦋0⦌) := by
  intro hv
  obtain ⟨n, hn⟩ := Finite.bddAbove_range (fun v : V _⦋0⦌ => height (f.app _ v))
  obtain ⟨v, hv⟩ := unbounded_vertices f h (n + 1)
  exact Nat.not_succ_le_self _ (hv.trans (hn ⟨v, rfl⟩))

end EtaleHomotopy.Parity
