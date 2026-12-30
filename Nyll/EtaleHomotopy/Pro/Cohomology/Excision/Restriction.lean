/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Neighborhood

/-!
# Restriction of an attachment to a neighborhood

If the new space is replaced by an open neighborhood of its attaching
locus and the pushout by the corresponding extended neighborhood, the
resulting square is still a pushout.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Excision.Space

open Subdivision

variable {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

private theorem isPushout_of_forget
    (sq : IsPushout ((forget TopCat).map t) ((forget TopCat).map l)
      ((forget TopCat).map r) ((forget TopCat).map b))
    (ho : ∀ S : Set P, IsOpen (r ⁻¹' S) → IsOpen (b ⁻¹' S) → IsOpen S) :
    IsPushout t l r b := by
  let F := forget TopCat.{u}
  refine IsPushout.mk' (F.map_injective ?_) ?_ ?_
  · rw [F.map_comp, F.map_comp]
    exact sq.w
  · intro T φ ψ er eb
    refine F.map_injective (sq.hom_ext ?_ ?_)
    · exact F.congr_map er
    · exact F.congr_map eb
  · intro T f g e
    obtain ⟨φ, hφ, hφ'⟩ := sq.exists_desc (F.map f) (F.map g) (F.congr_map e)
    have hc : Continuous (φ : P → T) := by
      rw [continuous_def]
      intro S hS
      refine ho _ ?_ ?_
      · change IsOpen (((forget TopCat).map r ≫ φ) ⁻¹' S)
        rw [hφ]
        exact hS.preimage f.hom.continuous
      · change IsOpen (((forget TopCat).map b ≫ φ) ⁻¹' S)
        rw [hφ']
        exact hS.preimage g.hom.continuous
    exact ⟨TopCat.ofHom ⟨φ, hc⟩, F.map_injective hφ, F.map_injective hφ'⟩

/-- Factor a continuous map through a subspace containing its image. -/
def into (t : A ⟶ B) {U : Set B} (hU : Set.range t ⊆ U) : A ⟶ TopCat.of U :=
  TopCat.ofHom ⟨fun a ↦ ⟨t a, hU ⟨a, rfl⟩⟩, t.hom.continuous.subtype_mk _⟩

/-- The old space is contained in the extended neighborhood. -/
theorem range_subset (r : B ⟶ P) (b : D ⟶ P) (U : Set B) :
    Set.range b ⊆ neighborhood r b U := Set.subset_union_left

/-- The old space with codomain restricted to the extended neighborhood. -/
abbrev old (r : B ⟶ P) (b : D ⟶ P) (U : Set B) := into b (range_subset r b U)

/-- The attaching map with domain and codomain restricted to the neighborhoods. -/
abbrev attach (r : B ⟶ P) (b : D ⟶ P) (U : Set B) :=
  subspaceMap r (mapsTo_neighborhood r b U)

variable (sq : IsPushout t l r b) (ht : IsClosedEmbedding t) {U : Set B}
  (hU : Set.range t ⊆ U)

include sq in
/-- The restriction of the pushout diagram is commutative. -/
theorem restriction_comm : into t hU ≫ attach r b U = l ≫ old r b U := by
  exact ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext (ConcreteCategory.congr_hom sq.w x)

include sq ht hU

private theorem restriction_forget :
    IsPushout ((forget TopCat).map (into t hU)) ((forget TopCat).map l)
      ((forget TopCat).map (attach r b U)) ((forget TopCat).map (old r b U)) := by
  let F := forget TopCat.{u}
  have hb : Mono (F.map (old r b U)) := (mono_iff_injective _).mpr
    (fun _ _ e ↦ injective sq ht.injective (Subtype.ext_iff.mp e))
  apply IsPushout.flip
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨F.congr_map (restriction_comm sq hU).symm, ?_, ?_⟩
    · exact fun _ _ h ↦ ht.injective (Subtype.ext_iff.mp h.2)
    · intro y x e
      obtain ⟨a, ha, ha'⟩ := (eq_iff sq ht.injective x.val y).mp (Subtype.ext_iff.mp e.symm)
      exact ⟨a, ha', Subtype.ext ha⟩
  · refine Set.eq_univ_of_forall fun p ↦ ?_
    obtain ⟨y, hy⟩ | ⟨x, hx, he⟩ := p.property
    · exact Or.inl ⟨y, Subtype.ext hy⟩
    · exact Or.inr ⟨⟨x, hx⟩, Subtype.ext he⟩
  · intro x y hx hy e
    exact Subtype.ext (injOn_compl sq
      (fun ⟨a, ha⟩ ↦ hx ⟨a, Subtype.ext ha⟩)
      (fun ⟨a, ha⟩ ↦ hy ⟨a, Subtype.ext ha⟩) (Subtype.ext_iff.mp e))

/-- Restricting the attachment to these open neighborhoods gives a pushout. -/
theorem restriction (ho : IsOpen U) :
    IsPushout (into t hU) l (attach r b U) (old r b U) := by
  refine isPushout_of_forget (restriction_forget sq ht hU) ?_
  intro S hr hb
  rw [(isOpen_neighborhood sq ht U hU ho).isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
    isOpen_iff sq]
  constructor
  · have e : r ⁻¹' (Subtype.val '' S) = Subtype.val '' (attach r b U ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨y, hy, he⟩
        have hx : x ∈ U := (preimage_neighborhood sq ht U hU).le
          (show r x ∈ neighborhood r b U from he ▸ y.property)
        exact ⟨⟨x, hx⟩, show attach r b U ⟨x, hx⟩ ∈ S from
          (Subtype.ext he : y = attach r b U ⟨x, hx⟩) ▸ hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨attach r b U x, hx, rfl⟩
    rw [e]
    exact ho.isOpenMap_subtypeVal _ hr
  · have e : b ⁻¹' (Subtype.val '' S) = old r b U ⁻¹' S := by
      ext y
      constructor
      · rintro ⟨p, hp, he⟩
        exact show old r b U y ∈ S from (Subtype.ext he : p = old r b U y) ▸ hp
      · exact fun h ↦ ⟨old r b U y, h, rfl⟩
    rw [e]
    exact hb

end EtaleHomotopy.Excision.Space
