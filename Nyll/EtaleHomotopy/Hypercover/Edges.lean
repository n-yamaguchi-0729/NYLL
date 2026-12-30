/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Ordinary

/-!
# Edges and vertices of an étale hypercover

In degree one the matching object is the fiber product of two copies of the
scheme of vertices over the base. In particular two points in the same fiber
of the augmentation are joined by an edge.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open SimplexCategory

namespace EtaleDiagram

variable {X T : Scheme.{u}} (U : EtaleDiagram X (belowDegree 1))

private def endpointBoundary (x y : T ⟶ U.obj 0 (by decide))
    (h : x ≫ U.π 0 (by decide) = y ≫ U.π 0 (by decide)) :
    U.Boundary (x ≫ U.π 0 (by decide)) where
  app {m} a hm := by
    cases m with
    | zero => exact if a = δ (1 : Fin 2) then x else y
    | succ m => exact (Nat.not_succ_le_zero m (Nat.le_of_lt_succ hm)).elim
  w {m} a hm := by
    have hm' := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
    subst m
    change (if a = δ (1 : Fin 2) then x else y) ≫ _ = _
    split
    · rfl
    · exact h.symm
  naturality {l m} a b hl hm := by
    have hl' := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
    have hm' := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
    subst l m
    rw [Subsingleton.elim a (𝟙 ⦋0⦌), Category.id_comp, U.map_id, Category.comp_id]

/-- The two endpoints identify the first matching scheme with a fiber product. -/
theorem isPullback_matchingOne :
    IsPullback (U.face (δ (1 : Fin 2)) (by decide)) (U.face (δ (0 : Fin 2)) (by decide))
      (U.π 0 (by decide)) (U.π 0 (by decide)) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [U.face_π, U.face_π]
  · intro T a b h₁ h₀
    refine U.matching_ext ?_ fun {m} f hm => ?_
    · rw [← U.face_π (δ (1 : Fin 2)) (by decide), ← Category.assoc, ← Category.assoc, h₁]
    · have hm' := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hm)
      subst m
      obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero f
      fin_cases i
      · rw [δ_one_eq_const] at h₁
        exact h₁
      · rw [δ_zero_eq_const] at h₀
        exact h₀
  · intro T x y h
    refine ⟨(U.endpointBoundary x y h).lift, ?_, ?_⟩
    · rw [Boundary.lift_face]
      rfl
    · rw [Boundary.lift_face]
      rfl

end EtaleDiagram

namespace Hypercover

variable {X : Scheme.{u}} (U : Hypercover X)

/-- The augmentation from the scheme of vertices is surjective. -/
theorem surjective_zero : Surjective (U.π 0 trivial) := by
  have := U.surjective 0
  rw [← U.comparison_π 0 trivial]
  infer_instance

/-- The augmentation is surjective in every degree by taking degenerate simplices. -/
theorem surjective_π (n : ℕ) : Surjective (U.π n trivial) := by
  have := U.surjective_zero
  constructor
  intro x
  obtain ⟨v, rfl⟩ := (U.π 0 trivial).surjective x
  let a := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  exact ⟨U.map a trivial trivial v, by rw [← Scheme.Hom.comp_apply, U.map_π]⟩

/-- Two points of the scheme of vertices in the same fiber are endpoints of an edge. -/
theorem exists_edge (x y : U.obj 0 trivial) (h : U.π 0 trivial x = U.π 0 trivial y) :
    ∃ z : U.obj 1 trivial, U.map (δ (1 : Fin 2)) trivial trivial z = x ∧
      U.map (δ (0 : Fin 2)) trivial trivial z = y := by
  have := U.surjective 1
  obtain ⟨t, ht, ht'⟩ := Scheme.exists_preimage_of_isPullback
    (U.prior 1 trivial).isPullback_matchingOne x y h
  obtain ⟨z, rfl⟩ := (U.comparison 1 trivial).surjective t
  refine ⟨z, ?_, ?_⟩
  · rw [← U.comparison_face trivial (δ (1 : Fin 2)) (by decide)]
    exact ht
  · rw [← U.comparison_face trivial (δ (0 : Fin 2)) (by decide)]
    exact ht'

end Hypercover

end EtaleHomotopy
