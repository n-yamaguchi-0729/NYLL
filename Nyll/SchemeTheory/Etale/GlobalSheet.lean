/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SplitSections
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Sections of a split finite étale map over a connected scheme

The image of each sheet in the pullback is open and closed. A morphism
from a connected scheme meeting this image factors through the sheet.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Stacks.Etale.IsSplitOver

/-- A point of a split finite étale scheme with connected source
is given by a single sheet on the whole source. -/
theorem exists_eq_sheet {P X U Z : Scheme.{u}} {f : P ⟶ X} [IsFinite f] [Etale f]
    {a : U ⟶ X} (s : IsSplitOver f a) [ConnectedSpace Z]
    (z : Z ⟶ U) (b : Z ⟶ P) (hb : b ≫ f = z ≫ a) :
    ∃ i : s.I, z ≫ s.sheet i = b := by
  let d := IsPullback.of_hasPullback f a
  let c := pullback.lift b z hb
  obtain ⟨i, hi⟩ := s.exists_mem_range_sectionOfIsPullback d (c (Classical.arbitrary Z))
  let t := s.sectionOfIsPullback d i
  have ht : t ≫ pullback.snd f a = 𝟙 U := s.sectionOfIsPullback_comp_snd d i
  have hf : t ≫ pullback.fst f a = s.sheet i := s.sectionOfIsPullback_comp_fst d i
  have : IsOpenImmersion t := s.isOpenImmersion_sectionOfIsPullback d i
  have : IsClosedImmersion (t ≫ pullback.snd f a) := by rw [ht]; infer_instance
  have : IsClosedImmersion t := IsClosedImmersion.of_comp t (pullback.snd f a)
  have hcl : IsClopen (Set.range t) :=
    ⟨t.isClosedMap.isClosed_range, t.isOpenMap.isOpen_range⟩
  have hle : Set.range c ⊆ Set.range t := by
    rw [Set.range_subset_iff]
    intro x
    exact show x ∈ c ⁻¹' Set.range t from
      (hcl.preimage c.continuous).eq_univ ⟨_, hi⟩ ▸ Set.mem_univ _
  have h := IsOpenImmersion.lift_fac t c hle
  have hl : IsOpenImmersion.lift t c hle = z := by
    simpa only [Category.assoc, ht, Category.comp_id, c, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd f a) h
  refine ⟨i, ?_⟩
  rw [← hl, ← hf, ← Category.assoc, h]
  exact pullback.lift_fst _ _ _

end Stacks.Etale.IsSplitOver
