/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

/-! # Alexander–Whitney products from two order embeddings -/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace Scheme.OrderedAffineCover

/-- Embed the first block of vertices in the simplex. -/
def prefixVertices {a b n : ℕ} (h : a + b = n) : Fin (a + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun i : Fin (a + 1) => (⟨i.val, by omega⟩ : Fin (n +
    1))) (fun _ _ hlt => hlt)

/-- Embed the last block of vertices in the simplex. -/
def suffixVertices {a b n : ℕ} (h : a + b = n) : Fin (b + 1) ↪o Fin (n + 1) :=
  OrderEmbedding.ofStrictMono (fun i : Fin (b + 1) => (⟨a + i.val, by omega⟩ : Fin (n + 1)))
    (fun _ _ hlt => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hlt) _))

variable {V : Scheme.{u}} (K : V.OrderedAffineCover)

/-- Restrict an ordered tuple along an order embedding. -/
def subtuple {m n : ℕ} (θ : Fin (m + 1) ↪o Fin (n + 1)) (s : K.Idx n) : K.Idx m :=
  ⟨s.val ∘ θ, s.property.comp θ.strictMono⟩

/-- Select the initial face for the cup product. -/
def frontFace (a b n : ℕ) (h : a + b = n) := K.subtuple (prefixVertices h)
/-- Select the final face for the cup product. -/
def backFace (a b n : ℕ) (h : a + b = n) := K.subtuple (suffixVertices h)

end Scheme.OrderedAffineCover

namespace OModulePresheaf

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)}
variable (F : OModulePresheaf π) (K : V.OrderedAffineCover)

/-- Restrict both entries to a common open before acting on the second. -/
def cupSection {T U W : V.Opens} (left : T ≤ U) (right : T ≤ W)
    (r : (unit π).obj U) (x : F.obj W) : F.obj T :=
  (V.presheaf.map (homOfLE left).op).hom r • F.res right x

/-- The Čech cup product of a scalar cochain with a module cochain. -/
def cup (a b n : ℕ) (h : a + b = n) (α : (unit π).cochain K a) (β : F.cochain K b) :
    F.cochain K n := fun s =>
  F.cupSection
    (Stacks.CechKunneth.inter_le_comp K.U (Scheme.OrderedAffineCover.prefixVertices h) s.val)
    (Stacks.CechKunneth.inter_le_comp K.U (Scheme.OrderedAffineCover.suffixVertices h) s.val)
    (α (K.frontFace a b n h s)) (β (K.backFace a b n h s))

end OModulePresheaf

end AlgebraicGeometry
