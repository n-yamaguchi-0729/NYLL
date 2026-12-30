/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Space
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Open

/-!
# Neighborhoods in an attachment

An open neighborhood of the attaching locus extends across the pushout
by adjoining the old space. On the open complement of the old space the
attachment map has a continuous inverse. Thus the enlarged neighborhood
and its preimage form an excision square.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Excision.Space

open Subdivision

variable {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  (sq : IsPushout t l r b) (ht : IsClosedEmbedding t) (U : Set B)

/-- Extend a neighborhood in the new space by the old space. -/
def neighborhood (r : B ⟶ P) (b : D ⟶ P) (U : Set B) : Set P := Set.range b ∪ r '' U

/-- The original neighborhood maps into its extension. -/
theorem mapsTo_neighborhood (r : B ⟶ P) (b : D ⟶ P) (U : Set B) :
    Set.MapsTo r U (neighborhood r b U) :=
  fun x hx ↦ Or.inr ⟨x, hx, rfl⟩

include sq ht

/-- The new piece is injective off the old space. -/
theorem injOn_preimage : Set.InjOn r (r ⁻¹' (Set.range b)ᶜ) := by
  apply (injOn_compl sq).mono
  intro x hx
  exact fun h ↦ hx ((mem_range_iff sq ht.injective x).mpr h)

/-- A continuous inverse to the attaching map over the complement of the old space. -/
theorem exists_inverse :
    ∃ g : TopCat.of ((Set.range b)ᶜ : Set P) ⟶ B, ∀ y, r (g y) = y.val := by
  let V := (Set.range b)ᶜ
  have hV : IsOpen V := (isClosedEmbedding sq ht).isClosed_range.isOpen_compl
  have h : ∀ y : V, ∃ x, r x = y.val :=
    fun y ↦ (cases_point sq y).resolve_right y.property
  choose g hg using h
  refine ⟨TopCat.ofHom ⟨g, ?_⟩, hg⟩
  rw [continuous_def]
  intro S hS
  let W := r '' (r ⁻¹' V ∩ S)
  have hW : IsOpen W := by
    rw [isOpen_iff sq]
    have e : r ⁻¹' W = r ⁻¹' V ∩ S := by
      ext x
      constructor
      · rintro ⟨z, hz, he⟩
        have hx : r x ∈ V := he ▸ hz.1
        exact (injOn_preimage sq ht hz.1 hx he) ▸ hz
      · exact fun hx ↦ ⟨x, hx, rfl⟩
    have e' : b ⁻¹' W = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y ↦ ?_
      rintro ⟨z, hz, he⟩
      exact hz.1 ⟨y, he.symm⟩
    rw [e, e']
    exact ⟨(hV.preimage r.hom.continuous).inter hS, isOpen_empty⟩
  have e : g ⁻¹' S = Subtype.val ⁻¹' W := by
    ext y
    have hy : r (g y) ∈ V := (hg y).symm ▸ y.property
    constructor
    · exact fun h ↦ ⟨g y, ⟨hy, h⟩, hg y⟩
    · rintro ⟨z, hz, he⟩
      change g y ∈ S
      rw [← injOn_preimage sq ht hz.1 hy (he.trans (hg y).symm)]
      exact hz.2
  rw [e]
  exact hW.preimage continuous_subtypeVal

variable (hU : Set.range t ⊆ U)
include hU

/-- The extended neighborhood has precisely the prescribed inverse image. -/
theorem preimage_neighborhood : r ⁻¹' neighborhood r b U = U := by
  refine Set.Subset.antisymm ?_ (mapsTo_neighborhood r b U)
  intro x hx
  by_cases h : r x ∈ Set.range b
  · exact hU ((mem_range_iff sq ht.injective x).mp h)
  obtain ⟨y, hy, he⟩ := Or.resolve_left hx h
  have hy' : r y ∉ Set.range b := he.symm ▸ h
  exact (injOn_preimage sq ht hy' h he) ▸ hy

/-- The extended neighborhood is open. -/
theorem isOpen_neighborhood (ho : IsOpen U) : IsOpen (neighborhood r b U) := by
  rw [isOpen_iff sq, preimage_neighborhood sq ht U hU]
  have e : b ⁻¹' neighborhood r b U = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ Or.inl ⟨y, rfl⟩
  rw [e]
  exact ⟨ho, isOpen_univ⟩

/-- Singular chains satisfy excision for the neighborhood square. -/
theorem neighborhood_excision (ho : IsOpen U) :
    IntegralExcision
      ((subspaceSquare r (mapsTo_neighborhood r b U)).map TopCat.toSSet) := by
  obtain ⟨g, hg⟩ := exists_inverse sq ht
  exact open_excision r (mapsTo_neighborhood r b U)
    (fun x hx ↦ (preimage_neighborhood sq ht U hU).le hx)
    (isOpen_neighborhood sq ht U hU ho) (Set.range b)ᶜ
    (isClosedEmbedding sq ht).isClosed_range.isOpen_compl
    (fun y ↦ (em (y ∈ Set.range b)).imp_left Or.inl) g hg (injOn_preimage sq ht)

end EtaleHomotopy.Excision.Space
