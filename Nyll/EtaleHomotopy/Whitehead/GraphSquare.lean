/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.GraphEquivalence
public import Nyll.EtaleHomotopy.Whitehead.Strictification

/-!
# Strict squares between graph inclusions

Given a square in the pointed homotopy category, fix three of its sides.
The fourth admits a representative on the graph replacements which
commutes strictly, even when the given horizontal maps are not monic.
-/

@[expose] public section

noncomputable section

open CategoryTheory CartesianMonoidalCategory

universe u

namespace EtaleHomotopy.Whitehead.Graph

open PointedSSet

variable {A B X Y : PointedSSet.{u}}

theorem target_ext {S : PointedSSet.{u}} {p q : S ⟶ target X Y}
    (h₁ : p.right ≫ first X Y = q.right ≫ first X Y)
    (h₂ : p ≫ projection X Y = q ≫ projection X Y) : p = q := by
  refine Under.UnderMorphism.ext ?_
  apply CartesianMonoidalCategory.hom_ext
  · exact h₁
  · exact congrArg (Under.forget _).map h₂

/-- A refinement on the graph with prescribed map on the source coordinate. -/
def change (a : A ⟶ X) (t : target A B ⟶ Y) : target A B ⟶ target X Y :=
  Under.homMk (lift (first A B ≫ Envelope.map a.right) t.right) (by
    erw [comp_lift, ← Category.assoc, mark_first, Category.assoc, Envelope.inclusion_map,
      ← Category.assoc, Under.w, Under.w]
    rfl)

@[reassoc]
theorem change_first (a : A ⟶ X) (t : target A B ⟶ Y) :
    (change a t).right ≫ first X Y = first A B ≫ Envelope.map a.right :=
  lift_fst _ _

@[reassoc]
theorem change_projection (a : A ⟶ X) (t : target A B ⟶ Y) :
    change a t ≫ projection X Y = t :=
  Under.UnderMorphism.ext (lift_snd _ _)

theorem inclusion_change (u : A ⟶ B) (v : X ⟶ Y) (a : A ⟶ X) (t : target A B ⟶ Y)
    (h : inclusion u ≫ t = a ≫ v) :
    inclusion u ≫ change a t = a ≫ inclusion v := by
  apply target_ext
  · rw [Under.comp_right, Under.comp_right, Category.assoc, change_first,
      inclusion_first_assoc, Envelope.inclusion_map, Category.assoc, inclusion_first]
  · rw [Category.assoc, change_projection, h, Category.assoc, inclusion_projection]

/-- Lift a square commuting up to pointed homotopy to a strict square of monomorphisms. -/
theorem exists_square (u : A ⟶ B) (v : X ⟶ Y) [SSet.KanComplex Y.right]
    (a : A ⟶ X) (b : quotient.obj B ⟶ quotient.obj Y)
    (e : quotient.map u ≫ b = quotient.map a ≫ quotient.map v) :
    ∃ d : target A B ⟶ target X Y, inclusion u ≫ d = a ≫ inclusion v ∧
      quotient.map d ≫ quotient.map (projection X Y) = quotient.map (projection A B) ≫ b := by
  obtain ⟨t, h, ht⟩ := exists_strict_extension (inclusion u)
    (quotient.map (projection A B) ≫ b) (a ≫ v) (by
      rw [← Category.assoc, ← quotient.map_comp, inclusion_projection, e, quotient.map_comp])
  refine ⟨change a t, inclusion_change u v a t h, ?_⟩
  rw [← quotient.map_comp, change_projection, ht]

end EtaleHomotopy.Whitehead.Graph
