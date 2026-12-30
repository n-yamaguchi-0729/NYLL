/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal

/-!
# Descending a smooth neighbourhood through base change

A smooth open of a pullback maps to the smooth locus when the original
map is flat. Inside this locus the dimension stratum of Stacks 02NM gives
one open containing the entire image, with no choice of charts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

theorem exists_smoothOpen_of_pullback {X Y T : Scheme.{u}} (f : X ⟶ Y)
    [Flat f] [LocallyOfFinitePresentation f] (t : T ⟶ Y) (n : ℕ)
    (U : (pullback f t).Opens) [SmoothOfRelativeDimension n (U.ι ≫ pullback.snd f t)] :
    ∃ W : X.Opens, (pullback.fst f t) '' (U : Set ↥(pullback f t)) ⊆ W ∧
      SmoothOfRelativeDimension n (W.ι ≫ f) := by
  have : Smooth (U.ι ≫ pullback.snd f t) := SmoothOfRelativeDimension.smooth n _
  have smoothOn : U.ι ⁻¹ᵁ (pullback.fst f t ⁻¹ᵁ f.smoothLocus) = ⊤ := by
    rw [← Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (IsPullback.of_hasPullback f t)
      (Or.inl inferInstance), Scheme.Hom.preimage_smoothLocus_eq,
      Scheme.Hom.smoothLocus_eq_top]
  let j := f.smoothLocus.ι
  have : Smooth (j ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact f.smoothLocus.ι_preimage_self
  let cm := isCohenMacaulay_fiber_of_smooth (j ≫ f)
  let V := relativeDimensionOpen (j ≫ f) cm n
  refine ⟨j ''ᵁ V, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    let z : U := ⟨y, hy⟩
    have hz : z ∈ U.ι ⁻¹ᵁ (pullback.fst f t ⁻¹ᵁ f.smoothLocus) := by
      rw [smoothOn]
      trivial
    let w : f.smoothLocus := ⟨pullback.fst f t y, hz⟩
    refine ⟨w, (mem_relativeDimensionOpen (j ≫ f) cm n w).mpr ?_, rfl⟩
    have eq := (relativeDimensionFunction_apply (j ≫ f) cm w).symm.trans
      ((fiberDimensionAt_comp_openImmersion j f w).trans
        ((topologicalKrullDimAt_fiber_eq_of_isPullback (IsPullback.of_hasPullback f t) y).symm.trans
          (fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (pullback.snd f t) (n := n) z)))
    exact_mod_cast eq
  · have : SmoothOfRelativeDimension n (V.ι ≫ j ≫ f) :=
      smoothOfRelativeDimension_relativeDimensionOpen (j ≫ f) n
    rw [← Scheme.Hom.isoImage_inv_ι j V, Category.assoc]
    have h : SmoothOfRelativeDimension (0 + n) ((j.isoImage V).inv ≫ V.ι ≫ j ≫ f) := inferInstance
    rwa [zero_add] at h

theorem
exists_mem_and_smoothOfRelativeDimension_one_of_smoothOfRelativeDimension_opensRestrict_pullback_snd
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [Flat c] [LocallyOfFinitePresentation c]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (Ω : (pullback c x).Opens) (hΩ : SmoothOfRelativeDimension 1 (Ω.ι ≫ pullback.snd c x)) :
    ∀ y ∈ (pullback.fst c x).base '' (Ω : Set ↥(pullback c x)),
      ∃ W : C.Opens, y ∈ W ∧ SmoothOfRelativeDimension 1 (W.ι ≫ c) := by
  obtain ⟨W, image, smooth⟩ := exists_smoothOpen_of_pullback c x 1 Ω
  exact fun _ hy => ⟨W, image hy, smooth⟩

end AlgebraicGeometry
