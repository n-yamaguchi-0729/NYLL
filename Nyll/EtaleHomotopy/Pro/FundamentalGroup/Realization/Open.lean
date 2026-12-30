/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Pushout
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Small
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Neighborhood

/-!
# Excision for edge cocycles

In the neighborhood square of a topological attachment, singular cocycles
and changes of frame glue. Restrict the two larger spaces to the small
simplices of the two-set open covers and apply the simplicial pushout.
-/

@[expose] public section

open CategoryTheory Limits Topology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Excision

open Subdivision EdgeCocycle

variable (G : Type u) [Group G] {X Y : TopCat.{u}}

private theorem twoSets_bijective (V W : Set X) (hV : IsOpen V) (hW : IsOpen W)
    (h : ∀ x, x ∈ V ∨ x ∈ W) :
    Function.Bijective ((twoSets V W).ι.app (op ⦋0⦌)) ∧
    Function.Bijective (fun c : EdgeCocycle G (TopCat.toSSet.obj X) ↦
      c.pullback (twoSets V W).ι) := by
  let U : Bool → Set X := fun i ↦ cond i V W
  have hc : ∀ x, ∃ i, x ∈ U i :=
    fun x ↦ (h x).elim (fun hx ↦ ⟨true, hx⟩) (fun hx ↦ ⟨false, hx⟩)
  have ho : ∀ i, IsOpen (U i) := by
    rintro (_ | _)
    · exact hW
    · exact hV
  exact ⟨bijective_small_vertices U hc, bijective_restriction U ho hc⟩

/-- Singular cocycles glue across an open cover if the map is a homeomorphism
over the second open set. -/
theorem open_gluing {U : Set X} {O : Set Y} (f : X ⟶ Y)
    (hU : Set.MapsTo f U O) (hpre : ∀ x, f x ∈ O → x ∈ U) (hO : IsOpen O)
    (V : Set Y) (hV : IsOpen V) (hcover : ∀ y, y ∈ O ∨ y ∈ V)
    (g : TopCat.of V ⟶ X) (hfg : ∀ y, f (g y) = y.val) (hinj : Set.InjOn f (f ⁻¹' V)) :
    Gluing G (TopCat.toSSet.map (inclusion U)) (TopCat.toSSet.map (subspaceMap f hU))
      (TopCat.toSSet.map f) (TopCat.toSSet.map (inclusion O)) := by
  have hopen : IsOpen U := by
    rw [show U = f ⁻¹' O from Set.ext fun x ↦ ⟨fun hx ↦ hU hx, hpre x⟩]
    exact hO.preimage f.hom.continuous
  have hcover' : ∀ x, x ∈ U ∨ x ∈ f ⁻¹' V :=
    fun x ↦ (hcover (f x)).imp (hpre x) id
  have hV' : Set.MapsTo f (f ⁻¹' V) V := fun _ hx ↦ hx
  have sq := (twoSets_pushout f hU hV' hpre g
    (fun y ↦ show f (g y) ∈ V by rw [hfg]; exact y.property) hfg hinj).flip
  obtain ⟨hi, hi'⟩ := twoSets_bijective G _ _ hopen (hV.preimage f.hom.continuous) hcover'
  obtain ⟨hj, hj'⟩ := twoSets_bijective G O V hO hV hcover
  exact (Gluing.of_isPushout G sq).of_restriction (twoSets U (f ⁻¹' V)).ι (twoSets O V).ι
    hi hj hi'.injective hj' (first_ι _ _) (twoSetsMap_ι f hU hV') (first_ι _ _)

namespace Space

variable {A B D P : TopCat.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- The neighborhood square of a closed attachment has gluing for singular cocycles. -/
theorem neighborhood_gluing (sq : IsPushout t l r b) (ht : IsClosedEmbedding t) (U : Set B)
    (hU : Set.range t ⊆ U) (ho : IsOpen U) :
    Gluing G (TopCat.toSSet.map (inclusion U))
      (TopCat.toSSet.map (subspaceMap r (mapsTo_neighborhood r b U)))
      (TopCat.toSSet.map r) (TopCat.toSSet.map (inclusion (neighborhood r b U))) := by
  obtain ⟨g, hg⟩ := exists_inverse sq ht
  exact open_gluing G r (mapsTo_neighborhood r b U)
    (fun x hx ↦ (preimage_neighborhood sq ht U hU).le hx)
    (isOpen_neighborhood sq ht U hU ho) (Set.range b)ᶜ
    (isClosedEmbedding sq ht).isClosed_range.isOpen_compl
    (fun y ↦ (em (y ∈ Set.range b)).imp_left Or.inl) g hg (injOn_preimage sq ht)

end Space

end EtaleHomotopy.Excision
