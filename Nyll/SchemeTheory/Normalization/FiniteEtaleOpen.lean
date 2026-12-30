/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.Normalization.IntegralOpen

/-!
# Normalization and finite-etale covers of open subschemes

Let `U ⟶ X` be an open immersion and let `W ⟶ U` be finite etale.
The relative normalization of `X` in the composite `W ⟶ X`, restricted
back to `U`, is canonically isomorphic to `W`.  This comparison does not
assert that the normalization is etale over all of `X`; that is the separate
purity step.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace AlgebraicGeometry.FiniteEtale

universe u

variable {X U : Scheme.{u}}

/-- The restriction of the relative normalization as a finite étale object over the
original open. The integral comparison identifies its projection with the cover. -/
noncomputable def normalizationRestriction
    [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (W : FiniteEtale U) : FiniteEtale U := by
  have : QuasiCompact j := inferInstance
  refine @FiniteEtale.mk U _ (pullback.snd (W.hom ≫ j).fromNormalization j)
    (IsFiniteEtale.of_stacks ?_)
  apply (MorphismProperty.cancel_left_of_respectsIso (P := finiteEtale)
    (Scheme.Hom.integralOpenNormalizationIso W.hom j).hom _).mp
  rw [Scheme.Hom.integralOpenNormalizationIso_hom_snd]
  exact (isFiniteEtale_iff _).mp W.prop

/-- The integral comparison lifts to an isomorphism in the finite étale category. -/
noncomputable def normalizationRestrictionIso
    [IsLocallyNoetherian X]
    (j : U ⟶ X) [IsOpenImmersion j] (W : FiniteEtale U) :
    W ≅ normalizationRestriction j W := by
  have : QuasiCompact j := inferInstance
  exact MorphismProperty.Over.isoMk (Scheme.Hom.integralOpenNormalizationIso W.hom j)
    (Scheme.Hom.integralOpenNormalizationIso_hom_snd W.hom j)

end AlgebraicGeometry.FiniteEtale
