/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Excision
public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Small
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Neighborhood

/-!
# Excision over coverings on a neighborhood square

Pulling back the inclusion of small simplices to a covering gives the
small subcomplex of that covering. Replacing both ambient spaces by
their small simplices thus reduces excision to a simplicial pushout.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u v

namespace EtaleHomotopy.CartesianCover

open Subdivision Excision

/-- The inverse image of a subcomplex computes the simplicial pullback. -/
theorem preimage_pullback {A B : SSet.{u}} (p : A ⟶ B) (S : B.Subcomplex) :
    IsPullback (S.preimage p).ι (S.fromPreimage p) p S.ι := by
  refine ⟨⟨rfl⟩, ⟨evaluationJointlyReflectsLimits _ fun i ↦ ?_⟩⟩
  have hi : IsPullback ((S.preimage p).ι.app i) ((S.fromPreimage p).app i)
      (p.app i) (S.ι.app i) := by
    rw [Types.isPullback_iff]
    refine ⟨rfl, fun _ _ h ↦ Subtype.ext h.1, fun x y h ↦ ?_⟩
    have e : p.app i x = y.val := h
    exact ⟨⟨x, show p.app i x ∈ S.obj _ from e.symm ▸ y.property⟩, rfl, Subtype.ext e⟩
  exact (isLimitMapConePullbackConeEquiv _ _).symm hi.isLimit

variable {X Y : TopCat.{u}}

/-- The small singular simplices of an open cover give an integral equivalence
over every covering of the singular set. -/
theorem small_equivalence {I : Type v} (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) :
    IntegralEquivalence (smallSimplices U).ι := by
  intro A P p hp i q sq
  exact IntegralEquivalence.change_pullback (preimage_pullback p _) sq (hp.quasiIso_small U hU hc)

/-- The special case of two open sets. -/
theorem twoSets_equivalence (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : ∀ x, x ∈ U ∨ x ∈ V) : IntegralEquivalence (twoSets U V).ι :=
  small_equivalence (fun i : Bool ↦ cond i U V) (by
    rintro (_ | _)
    · exact hV
    · exact hU)
    (fun x ↦ (hc x).elim (fun hx ↦ ⟨true, hx⟩) (fun hx ↦ ⟨false, hx⟩))

/-- Excision over coverings when a map of spaces is a homeomorphism
over the second open set. -/
theorem open_excision {U : Set X} {O : Set Y} (f : X ⟶ Y)
    (hU : Set.MapsTo f U O) (hpre : ∀ x, f x ∈ O → x ∈ U) (hO : IsOpen O)
    (V : Set Y) (hV : IsOpen V) (hcover : ∀ y, y ∈ O ∨ y ∈ V)
    (g : TopCat.of V ⟶ X) (hfg : ∀ y, f (g y) = y.val) (hinj : Set.InjOn f (f ⁻¹' V)) :
    CoverExcision ((subspaceSquare f hU).map TopCat.toSSet) := by
  have hopen : IsOpen U := by
    rw [show U = f ⁻¹' O from Set.ext fun x ↦ ⟨fun hx ↦ hU hx, hpre x⟩]
    exact hO.preimage f.hom.continuous
  have hcover' : ∀ x, x ∈ U ∨ x ∈ f ⁻¹' V :=
    fun x ↦ (hcover (f x)).imp (hpre x) id
  have hV' : Set.MapsTo f (f ⁻¹' V) V := fun _ hx ↦ hx
  have sq := (twoSets_pushout f hU hV' hpre g
    (fun y ↦ show f (g y) ∈ V by rw [hfg]; exact y.property) hfg hinj).flip
  have := mono_first U (f ⁻¹' V)
  have := mono_inclusion U
  exact (equivalence_iff_excision sq ((subspaceSquare f hU).map TopCat.toSSet)
    (𝟙 _) (twoSets U (f ⁻¹' V)).ι (𝟙 _) (twoSets O V).ι
    (by rw [Category.id_comp, first_ι])
    (by rw [Category.id_comp, Category.comp_id])
    (twoSetsMap_ι f hU hV').symm
    (by rw [Category.id_comp, first_ι])
    (IntegralEquivalence.of_isIso _)
    (twoSets_equivalence _ _ hopen (hV.preimage f.hom.continuous) hcover')
    (IntegralEquivalence.of_isIso _)).mp (twoSets_equivalence O V hO hV hcover)

open Excision.Space in
/-- The neighborhood square associated to a closed attachment satisfies
excision after arbitrary pullback to a covering. -/
theorem neighborhood_excision {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D}
    {r : B ⟶ P} {b : D ⟶ P} (sq : IsPushout t l r b) (ht : IsClosedEmbedding t)
    (U : Set B) (hU : Set.range t ⊆ U) (ho : IsOpen U) :
    CoverExcision ((subspaceSquare r (mapsTo_neighborhood r b U)).map TopCat.toSSet) := by
  obtain ⟨g, hg⟩ := exists_inverse sq ht
  exact open_excision r (mapsTo_neighborhood r b U)
    (fun x hx ↦ (preimage_neighborhood sq ht U hU).le hx)
    (isOpen_neighborhood sq ht U hU ho) (Set.range b)ᶜ
    (isClosedEmbedding sq ht).isClosed_range.isOpen_compl
    (fun y ↦ (em (y ∈ Set.range b)).imp_left Or.inl) g hg (injOn_preimage sq ht)

end EtaleHomotopy.CartesianCover
