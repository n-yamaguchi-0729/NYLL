/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Operators

/-!
# One-step extension of simplicial diagrams

The two kinds of indices, old and new, are kept separate while checking the
simplicial identities. The indexing proof is unique, so that a lower truncation
of the result recovers the original diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidDiagram.Layer

/-- A degree in a one-step extension, with the original index retained in the type. -/
inductive Position (n : ℕ) : ℕ → Type
  /-- A degree already present. -/
  | old {m : ℕ} (h : m < n) : Position n m
  /-- The added degree. -/
  | top : Position n n

variable {l m n k : ℕ}

instance : Subsingleton (Position n m) where
  allEq s t := by
    cases s <;> cases t
    · rfl
    · exact (Nat.lt_irrefl _ ‹m < m›).elim
    · exact (Nat.lt_irrefl _ ‹m < m›).elim
    · rfl

/-- Locate a degree of the enlarged truncation. -/
def position (m : ℕ) (h : m < n + 1) : Position n m := by
  by_cases e : m = n
  · subst m
    exact .top
  · exact .old (lt_of_le_of_ne (Nat.lt_succ_iff.mp h) e)

variable {P : PointFamily.{u}} {X : Scheme.{u}}
  {U : RigidDiagram P X (belowDegree n)} (L : U.Layer)

/-- The scheme occupying a position. -/
abbrev level {m : ℕ} : Position n m → Scheme.{u}
  | .old h => U.obj _ h
  | .top => L.obj

/-- Base of the rigid cover occupying a position. -/
abbrev base (_L : U.Layer) {m : ℕ} : Position n m → Scheme.{u}
  | .old h => (U.prior _ h).matching
  | .top => U.matching

/-- Projection at a position. -/
def projection {m : ℕ} (s : Position n m) : L.level s ⟶ L.base s :=
  match s with
  | .old h => U.comparison _ h
  | .top => L.p

/-- The given rigid cover at a position. -/
def rigid {m : ℕ} (s : Position n m) : RigidCover P (L.projection s) :=
  match s with
  | .old h => U.cover _ h
  | .top => L.cover

/-- Structural morphism at each position. -/
def structural {m : ℕ} (s : Position n m) : L.level s ⟶ X :=
  match s with
  | .old h => U.π _ h
  | .top => L.p ≫ U.matchingπ

/-- The action of an operator, including the endomorphisms in the new degree. -/
def action (a : ⦋m⦌ ⟶ ⦋k⦌) (s : Position n m) (t : Position n k) : L.level t ⟶ L.level s :=
  match s, t with
  | .old hm, .old hk => U.map a hm hk
  | .old hm, .top => L.down a hm
  | .top, .old hk => L.up a hk
  | .top, .top => L.endMap a

theorem structural_etale (s : Position n m) : Etale (L.structural s) := by
  cases s with
  | old h => exact U.etale _ h
  | top =>
    have := L.cover.etale
    change Etale (L.p ≫ U.matchingπ)
    infer_instance

@[reassoc (attr := simp)]
theorem action_structural (a : ⦋m⦌ ⟶ ⦋k⦌) (s : Position n m) (t : Position n k) :
    L.action a s t ≫ L.structural s = L.structural t := by
  cases s <;> cases t <;> simp only [action, structural, level]
  · exact U.map_π _ _ _
  · rw [down, Category.assoc, U.face_π]
  · rw [up_p_assoc, U.induced_π]
  · by_cases e : a = 𝟙 _
    · rw [e, endMap_id, Category.id_comp]
    rw [L.endMap_factor _ _ (image.fac a) (end_factor a e), Category.assoc,
      L.up_p_assoc, U.induced_π, down, Category.assoc, U.face_π]

@[simp]
theorem action_id (s : Position n m) : L.action (𝟙 _) s s = 𝟙 _ := by
  cases s with
  | old h => exact U.map_id _ h
  | top => exact L.endMap_id

@[reassoc]
theorem action_comp (h : U.Pointed) (a : ⦋l⦌ ⟶ ⦋m⦌) (b : ⦋m⦌ ⟶ ⦋k⦌)
    (s : Position n l) (t : Position n m) (v : Position n k) :
    L.action b t v ≫ L.action a s t = L.action (a ≫ b) s v := by
  cases s <;> cases t <;> cases v
  · exact (U.map_comp a b _ _ _).symm
  · exact L.down_map a b _ _
  · exact L.up_down b a _ _
  · exact L.endMap_down a b _
  · exact L.map_up h a b _ _
  · exact L.down_up h a b _
  · exact L.up_endMap h a b _
  · exact L.endMap_comp h a b

/-- Pointedness for every surjective operator of the enlarged diagram. -/
theorem action_preserves (h : U.Pointed) (a : ⦋m⦌ ⟶ ⦋k⦌) [Epi a]
    (s : Position n m) (t : Position n k) :
    (L.rigid t).Preserves (L.rigid s) (L.action a s t) := by
  cases s <;> cases t
  · exact h a _ _
  · exact (Nat.not_le_of_gt ‹m < n› (SimplexCategory.le_of_epi a)).elim
  · change (U.cover _ _).Preserves L.cover (L.up a _)
    rw [L.up_epi]
    exact L.preserves _ _
  · rw [SimplexCategory.eq_id_of_epi a, action_id]
    exact RigidCover.preserves_id _

/-- Assemble the schemes and operators over any supported family of positions. -/
def diagram (h : U.Pointed) {I : ℕ → Prop} (s : ∀ m, I m → Position n m) :
    EtaleDiagram X I where
  obj m hm := L.level (s m hm)
  π m hm := L.structural (s m hm)
  etale m hm := L.structural_etale (s m hm)
  map a hm hk := L.action a (s _ hm) (s _ hk)
  map_π a hm hk := L.action_structural a (s _ hm) (s _ hk)
  map_id m hm := L.action_id (s m hm)
  map_comp a b hl hm hk := (L.action_comp h a b (s _ hl) (s _ hm) (s _ hk)).symm

end RigidDiagram.Layer

end EtaleHomotopy
