/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# A covering criterion for a finite closed map

A locally injective closed map with finite fibers is open if its fibers
cannot shrink near any point. If an open neighborhood of one sheet
failed to meet a nearby fiber, that fiber would fit injectively into the
complement of the sheet in the original fiber.
-/

@[expose] public section

namespace Nyll.ModuliOfCurves.Comparison

open Set Filter Topology

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- Local injectivity and closedness give the missing openness. -/
theorem openMap_of_finite_fibers (hp : IsClosedMap p) (hi : IsLocallyInjective p)
    (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hc : ∀ x, ∀ᶠ y in 𝓝 x, Nat.card (p ⁻¹' {x}) ≤ Nat.card (p ⁻¹' {y})) :
    IsOpenMap p := by
  classical
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨e, he, rfl⟩
  let F := p ⁻¹' {p e}
  let z : F := ⟨e, rfl⟩
  let J := {w : F // w ≠ z}
  have : Finite F := hf (p e)
  choose V hV hv hI using fun j : J => hi j.val.val
  let W := U ∪ ⋃ j, V j
  have hW : IsOpen W := hU.union (isOpen_iUnion hV)
  have heW : p e ∉ p '' Wᶜ := by
    rintro ⟨w, hw, hw'⟩
    by_cases hwz : (⟨w, hw'⟩ : F) = z
    · have heq : w = e := congrArg Subtype.val hwz
      exact hw (Or.inl (heq.symm ▸ he))
    · exact hw (Or.inr (mem_iUnion_of_mem (⟨_, hwz⟩ : J) (hv _)))
  filter_upwards [(hp _ hW.isClosed_compl).isOpen_compl.mem_nhds heW, hc (p e)]
    with y hy hcard
  by_contra hn
  have h : ∀ w : p ⁻¹' {y}, ∃ j, w.val ∈ V j := by
    intro w
    have hw : w.val ∈ W := by
      by_contra hw'
      exact hy ⟨_, hw', w.property⟩
    exact mem_iUnion.mp (hw.resolve_left fun hw' => hn ⟨_, hw', w.property⟩)
  choose a ha using h
  have haI : Function.Injective a := by
    intro w u hwu
    exact Subtype.ext (hI (a w) (ha w) (hwu.symm ▸ ha u)
      (w.property.trans u.property.symm))
  have hlt : Nat.card J < Nat.card F := Finite.card_subtype_lt (p := fun w => w ≠ z)
    (x := z) (not_not.mpr rfl)
  exact hlt.not_ge (hcard.trans (Nat.card_le_card_of_injective a haI))

/-- A finite, locally injective closed continuous map from a Hausdorff
space with lower semicontinuous fiber cardinality is a covering map. -/
theorem covering_of_finite_fibers [T2Space E] (h : Continuous p)
    (hp : IsClosedMap p) (hi : IsLocallyInjective p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hc : ∀ x, ∀ᶠ y in 𝓝 x, Nat.card (p ⁻¹' {x}) ≤ Nat.card (p ⁻¹' {y})) :
    IsCoveringMap p := by
  have ho := openMap_of_finite_fibers hp hi hf hc
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  apply hp.isCoveringMapOn_of_isLocalHomeomorphOn (fun x _ => hf x)
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro e _
  obtain ⟨V, hV, heV, hI⟩ := hi e
  exact ⟨V, hV.mem_nhds heV, .of_continuous_injective_isOpenMap
    (h.comp continuous_subtypeVal) (Set.injOn_iff_injective.mp hI)
    (ho.comp hV.isOpenMap_subtypeVal)⟩

end Nyll.ModuliOfCurves.Comparison
