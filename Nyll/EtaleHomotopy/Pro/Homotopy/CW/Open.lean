/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.SmallPushout
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Open

/-!
# Homotopy gluing across a pair of open covers

Over one member of the cover the comparison is a homeomorphism.
For the remaining open subspace use a separate comparison map.
The pushout of small singular simplices and the small simplices
theorem give a homotopy equivalence on realization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CW

open Excision Subdivision

variable {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}
  {X Y : TopCat.{u}} {U : Set X} {O : Set Y}

private theorem two_sets (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (h : ∀ x, x ∈ U ∨ x ∈ V) :
    Compressible (Set.range (SSet.toTop.map (twoSets U V).ι)) := by
  let W := fun i : Bool ↦ cond i U V
  have hW : ∀ i, IsOpen (W i) := by
    rintro (_ | _)
    · exact hV
    · exact hU
  have hcover (x : X) : ∃ i, x ∈ W i :=
    (h x).elim (fun hx ↦ ⟨true, hx⟩) (fun hx ↦ ⟨false, hx⟩)
  intro K hK
  obtain ⟨k, hk⟩ := Grid.compact_mem W hW hcover hK
  exact ⟨⟨_, Grid.continuous_track (k + 1) X⟩, Grid.track_zero _, hk k le_rfl,
    fun _ hp ↦ Grid.track_mem W _ hp⟩

/-- Gluing criterion with a homeomorphism over the second open set. -/
theorem open_gluing [Mono t] (sq : IsPushout t l r b)
    (f : X ⟶ Y) (hU : Set.MapsTo f U O) (hpre : ∀ x, f x ∈ O → x ∈ U) (hO : IsOpen O)
    (V : Set Y) (hV : IsOpen V) (hcover : ∀ y, y ∈ O ∨ y ∈ V)
    (g : TopCat.of V ⟶ X) (hfg : ∀ y, f (g y) = y.val) (hinj : Set.InjOn f (f ⁻¹' V))
    (a : A ⟶ TopCat.toSSet.obj (TopCat.of U)) (c : B ⟶ TopCat.toSSet.obj X)
    (d : D ⟶ TopCat.toSSet.obj (TopCat.of O)) (e : P ⟶ TopCat.toSSet.obj Y)
    (ha : simplicialWeakEquivalences a) (hc : simplicialWeakEquivalences c)
    (hd : simplicialWeakEquivalences d)
    (ht : t ≫ c = a ≫ TopCat.toSSet.map (inclusion U))
    (hl : l ≫ d = a ≫ TopCat.toSSet.map (subspaceMap f hU))
    (hr : r ≫ e = c ≫ TopCat.toSSet.map f)
    (hb : b ≫ e = d ≫ TopCat.toSSet.map (inclusion O)) :
    simplicialWeakEquivalences e := by
  have hopen : IsOpen U := by
    rw [show U = f ⁻¹' O from Set.ext fun x ↦ ⟨fun hx ↦ hU hx, hpre x⟩]
    exact hO.preimage f.hom.continuous
  have hcover' : ∀ x, x ∈ U ∨ x ∈ f ⁻¹' V :=
    fun x ↦ (hcover (f x)).imp (hpre x) id
  have hV' : Set.MapsTo f (f ⁻¹' V) V := fun _ hx ↦ hx
  have sq' := (twoSets_pushout f hU hV' hpre g
    (fun y ↦ show f (g y) ∈ V by rw [hfg]; exact y.property) hfg hinj).flip
  have := mono_first U (f ⁻¹' V)
  exact small_pushout sq sq' (twoSets U (f ⁻¹' V)).ι (twoSets O V).ι (TopCat.toSSet.map f)
    (twoSetsMap_ι f hU hV').symm (two_sets _ _ hopen (hV.preimage f.hom.continuous) hcover')
    (weakEquivalence _ (two_sets _ _ hO hV hcover)) a c d e ha hc hd ht hl hr hb

end EtaleHomotopy.CW
