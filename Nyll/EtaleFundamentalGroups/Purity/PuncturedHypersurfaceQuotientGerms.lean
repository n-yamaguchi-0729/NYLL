/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Purity.PuncturedHypersurfaceGerms
public import Nyll.EtaleFundamentalGroups.Purity.PuncturedSpectrumQuotient
public import StacksFrontier.RingTheory.LocalRing.CotangentQuotient
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Restriction of neighbourhood germs to the actual quotient puncture

The target in Stacks Project, Lemma 58.22.1 is the punctured spectrum of
`R / (f)`. The previously constructed neighbourhood cone uses the pullback
of `Spec (R / (f))` to the puncture of `Spec R`. The cartesian square of the
actual quotient morphism gives an isomorphism between these schemes,
compatible with both projections.

Base change through that isomorphism transports faithfulness from the
geometric shrinking argument to the quotient puncture.

Source: https://stacks.math.columbia.edu/tag/0BLN
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.FiniteEtale.PuncturedHypersurface

universe u

/-- Restriction to the punctured quotient is faithful for a Noetherian local
ring, without completeness or local cohomology assumptions. -/
theorem restrictionToQuotientPuncture_faithful
    (R : Type u) [CommRing R] [IsLocalRing R] (f : R)
    (hf : f ∈ IsLocalRing.maximalIdeal R) [IsNoetherianRing R] :
    let hI : Ideal.span {f} ≤ IsLocalRing.maximalIdeal R :=
      (IsLocalRing.maximalIdeal R).span_singleton_le_iff_mem.mpr hf
    let : IsLocalRing (R ⧸ Ideal.span {f}) :=
      IsLocalRing.isLocalRing_quotient_of_le_maximalIdeal _ hI
    let e : Scheme.puncturedSpectrum (R ⧸ Ideal.span {f}) ≅ puncture R f :=
      (Scheme.puncturedSpectrumQuotientMorphism_isPullback R (Ideal.span {f}) hI).isoPullback
    (InverseLimitModel.localizedBaseChange (diagram R f) (cone R f) ⋙
      FiniteEtale.pullback e.hom).Faithful := by
  intro hI hLocal e
  let F := InverseLimitModel.localizedBaseChange (diagram R f) (cone R f)
  have hF : F.Faithful := restriction_faithful R f hf
  have hG : (FiniteEtale.pullback e.hom).Faithful := pullback_faithful_of_isDominant e.hom
  exact ⟨fun h => hF.map_injective (hG.map_injective h)⟩

end AlgebraicGeometry.FiniteEtale.PuncturedHypersurface
