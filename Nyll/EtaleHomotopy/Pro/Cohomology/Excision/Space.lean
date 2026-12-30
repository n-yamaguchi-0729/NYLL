/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# Pushouts of spaces along embeddings

We record the point identifications of an adjunction space, the final
topology criterion, and stability of closed embeddings under attachment.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Excision.Space

variable {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  (sq : IsPushout t l r b)

include sq

/-- Every point comes from one of the two summands of a pushout. -/
theorem cases_point (p : P) : (∃ x, r x = p) ∨ (∃ y, b y = p) :=
  Types.eq_or_eq_of_isPushout (sq.map (forget TopCat)) p

/-- Openness can be checked on the two spaces being glued. -/
theorem isOpen_iff (S : Set P) : IsOpen S ↔ IsOpen (r ⁻¹' S) ∧ IsOpen (b ⁻¹' S) := by
  refine ⟨fun h ↦ ⟨h.preimage r.hom.continuous, h.preimage b.hom.continuous⟩, ?_⟩
  rintro ⟨hr, hb⟩
  apply (TopCat.isOpen_iff_of_isColimit _ sq.isColimit S).mpr
  rintro (_ | _ | _)
  · exact hr.preimage t.hom.continuous
  · exact hr
  · exact hb

/-- Closedness can also be tested on each side. -/
theorem isClosed_iff (S : Set P) : IsClosed S ↔ IsClosed (r ⁻¹' S) ∧ IsClosed (b ⁻¹' S) := by
  rw [← isOpen_compl_iff, isOpen_iff sq, Set.preimage_compl, Set.preimage_compl,
    isOpen_compl_iff, isOpen_compl_iff]

/-- Away from the attaching locus, distinct points remain distinct. -/
theorem injOn_compl : Set.InjOn r (Set.range t)ᶜ := by
  classical
  let p : (B : Type u) ⟶ (Option B : Type u) :=
    TypeCat.ofHom fun x ↦ if x ∈ Set.range t then none else some x
  let q : (D : Type u) ⟶ (Option B : Type u) := TypeCat.ofHom fun _ ↦ none
  have e : (forget TopCat).map t ≫ p = (forget TopCat).map l ≫ q := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact ite_eq_left (show t x ∈ Set.range t from ⟨x, rfl⟩)
  let φ := (sq.map (forget TopCat)).desc p q e
  have hφ (x : B) (hx : x ∉ Set.range t) : φ (r x) = some x := by
    have h : φ (r x) = p x :=
      ConcreteCategory.congr_hom ((sq.map (forget TopCat)).inl_desc p q e) x
    exact h.trans (ite_eq_right hx)
  intro x hx y hy h
  exact Option.some.inj ((hφ x hx).symm.trans ((congrArg φ h).trans (hφ y hy)))

variable (ht : Function.Injective t)

include ht

/-- The other pushout inclusion is injective when the attaching
inclusion is injective. -/
theorem injective : Function.Injective b :=
  Types.pushoutCocone_inr_injective_of_isColimit (sq.map (forget TopCat)).isColimit ht

/-- An identification across the two spaces is witnessed by a point
of the attaching locus. -/
theorem eq_iff (x : B) (y : D) : r x = b y ↔ ∃ a, t a = x ∧ l a = y :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit (sq.map (forget TopCat)).isColimit ht x y

/-- Precisely the attaching locus maps to the old space. -/
theorem mem_range_iff (x : B) : r x ∈ Set.range b ↔ x ∈ Set.range t := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨a, ha, _⟩ := (eq_iff sq ht x y).mp hy.symm
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨l a, ((eq_iff sq ht _ _).mpr ⟨a, rfl, rfl⟩).symm⟩

omit ht in
/-- Attaching a space along a closed embedding keeps the old space
closed and preserves its topology. -/
theorem isClosedEmbedding (h : IsClosedEmbedding t) : IsClosedEmbedding b := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap b.hom.continuous
    (injective sq h.injective) fun S hS ↦ ?_
  rw [isClosed_iff sq, Set.preimage_image_eq _ (injective sq h.injective)]
  refine ⟨?_, hS⟩
  have e : r ⁻¹' (b '' S) = t '' (l ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨a, ha, rfl⟩ := (eq_iff sq h.injective _ _).mp e.symm
      exact ⟨a, hy, ha⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨l a, ha, ((eq_iff sq h.injective _ _).mpr ⟨a, rfl, rfl⟩).symm⟩
  rw [e]
  exact h.isClosedMap _ (hS.preimage l.hom.continuous)

end EtaleHomotopy.Excision.Space
