/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Extension
public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Compact
public import Nyll.EtaleHomotopy.Pro.Homotopy.Category

/-!
# The small simplices theorem for geometric realizations

Subdivision gives a deformation on every compact set. Homotopy extension
turns those local deformations into a single strong deformation retraction
of the whole singular realization onto the small realization.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial SSet unitInterval

universe u v

namespace EtaleHomotopy.CW

variable {A B : SSet.{u}} (i : A ⟶ B) [Mono i]

/-- A compact compression criterion for a realized simplicial subcomplex
to be a strong deformation retract. -/
theorem strong_retraction (h : Compressible (Set.range (SSet.toTop.map i))) :
    ∃ (r : C(|B|, |A|)) (G : C(|B|, C(I, |B|))),
      (∀ x, G x 0 = x) ∧ (∀ x, G x 1 = SSet.toTop.map i (r x)) ∧
      (∀ a t, G (SSet.toTop.map i a) t = SSet.toTop.map i a) ∧
      ∀ a, r (SSet.toTop.map i a) = a := by
  let H : C(|A|, C(I, |B|)) :=
    ⟨fun a ↦ ContinuousMap.const I (SSet.toTop.map i a), by fun_prop⟩
  obtain ⟨G, hG, hG', hG''⟩ := extend_into i h (ContinuousMap.id _) H
    (fun _ ↦ rfl) (fun a ↦ Set.mem_range_self a)
  let e := (closed i).isEmbedding.toHomeomorph
  let r : C(|B|, |A|) :=
    ⟨fun x ↦ e.symm ⟨G x 1, hG'' x⟩, e.symm.continuous.comp (by fun_prop)⟩
  have hr (x : |B|) : G x 1 = SSet.toTop.map i (r x) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨G x 1, hG'' x⟩).symm
  refine ⟨r, G, hG, hr, fun a t ↦ ?_, fun a ↦ (closed i).injective ?_⟩
  · rw [hG']
    rfl
  · rw [← hr, hG']
    rfl

/-- Compact compression detects a weak equivalence of simplicial subcomplexes. -/
theorem weakEquivalence (h : Compressible (Set.range (SSet.toTop.map i))) :
    simplicialWeakEquivalences i := by
  obtain ⟨r, G, hG, hG', _, hr⟩ := strong_retraction i h
  refine ⟨⟨(SSet.toTop.map i).hom, r, ?_, Homotopic.symm ?_⟩, rfl⟩
  · exact (ContinuousMap.ext hr : r.comp (SSet.toTop.map i).hom = ContinuousMap.id _) ▸
      Homotopic.refl _
  · exact ⟨⟨⟨fun z ↦ G z.2 z.1, by fun_prop⟩, hG, hG'⟩⟩

end EtaleHomotopy.CW

namespace EtaleHomotopy.Grid

open Subdivision

variable {Z : TopCat.{u}} {J : Type v} (U : J → Set Z)

/-- Small simplices for any open cover carry the entire weak homotopy type. -/
theorem small_weakEquivalence (hU : ∀ j, IsOpen (U j)) (hcover : ∀ z, ∃ j, z ∈ U j) :
    simplicialWeakEquivalences (smallSimplices U).ι := by
  apply CW.weakEquivalence
  intro K hK
  obtain ⟨l, hl⟩ := compact_mem U hU hcover hK
  exact ⟨⟨_, continuous_track (l + 1) Z⟩, track_zero _, hl l le_rfl,
    fun _ hp ↦ track_mem U _ hp⟩

end EtaleHomotopy.Grid
