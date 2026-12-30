/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcGluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealComapSupportSubsetRange

import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Stalk

/-! # Extending the section criterion from a smooth neighbourhood -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem AlgebraicGeometry.Scheme.Hom.isInvertible_ker_of_comp_eq_id_of_mem_opens
    {O : Type u} [CommRing O] [IsLocalRing O] {Y : Scheme.{u}} (πY : Y ⟶ Spec (CommRingCat.of O))
    [IsSeparated πY] (W : Y.Opens) [SmoothOfRelativeDimension 1 (W.ι ≫ πY)]
    (σ : Spec (CommRingCat.of O) ⟶ Y) (hσ : σ ≫ πY = 𝟙 _)
    (hW : σ.base (IsLocalRing.closedPoint O) ∈ W) : σ.ker.IsInvertible := by
  have full : σ ⁻¹ᵁ W = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem σ hW
  let i := (σ ⁻¹ᵁ W).ι
  have : IsIso i := isIso_of_isOpenImmersion_of_opensRange_eq_top i
    ((σ ⁻¹ᵁ W).opensRange_ι.trans full)
  have : IsClosedImmersion (σ ≫ πY) := by rw [hσ]; infer_instance
  have : IsClosedImmersion σ := IsClosedImmersion.of_comp σ πY
  apply Scheme.IdealSheafData.IsInvertible.of_comap_of_support_subset_range W.ι
  · rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq, Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    change t ∈ σ ⁻¹ᵁ W
    rw [full]
    trivial
  · have sec : (inv i ≫ (σ ∣_ W)) ≫ (W.ι ≫ πY) = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc (σ ∣_ W), morphismRestrict_ι, Category.assoc _ σ,
        hσ, Category.comp_id]
      exact IsIso.inv_hom_id i
    rw [← Stacks.Hilbert.ker_of_isPullback
      (isPullback_morphismRestrict σ W), ← Scheme.Hom.ker_comp_of_isIso (inv i) (σ ∣_ W)]
    exact Scheme.Hom.isInvertible_ker_of_comp_eq_id _ sec
