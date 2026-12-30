/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.ProperNormalization
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.FlatBaseChange

/-! # The cartesian square of the first maps in Stein factorization -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
variable [QuasiCompact f] [QuasiSeparated f] [UniversallyClosed f]
variable [IsAffine S] [IsAffine T]

/-- Compatibility of the actual normalization comparison with the affine
identifications coming from global sections. -/
lemma normalizationPullback_fst_normalizationIsoSpec :
    (f.normalizationPullback g ≫ pullback.fst f.fromNormalization g) ≫
        f.normalizationIsoSpec.hom =
      (pullback.snd f g).normalizationIsoSpec.hom ≫
        Spec.map (pullback.fst f g).appTop := by
  apply ext_of_isAffine
  rw [← cancel_mono (pullback.snd f g).toNormalization.appTop,
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  apply congrArg Scheme.Hom.appTop
  simp only [Category.assoc, toNormalization_normalizationPullback_fst_assoc,
    toNormalization_normalizationIsoSpec_hom_assoc,
    toNormalization_normalizationIsoSpec_hom]
  exact Scheme.toSpecΓ_naturality (pullback.fst f g)

omit [IsAffine S] [IsAffine T] in
/-- The Stacks comparison identifies the second square with the pullback
of the integral factor. Cancelling it from the outer square works over
arbitrary bases. -/
lemma isPullback_toNormalization_of_flat [Flat g] :
    IsPullback (pullback.snd f g).toNormalization (pullback.fst f g)
      (f.normalizationPullback g ≫ pullback.fst f.fromNormalization g)
      f.toNormalization := by
  have bottom : IsPullback
      (f.normalizationPullback g ≫ pullback.fst f.fromNormalization g)
      (pullback.snd f g).fromNormalization f.fromNormalization g := by
    refine (IsPullback.of_hasPullback f.fromNormalization g).of_iso'
      (asIso (f.normalizationPullback g)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ?_ ?_ ?_ ?_
    · exact (Category.comp_id _).symm
    · exact (normalizationPullback_snd f g).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
    · exact (Category.id_comp _).trans (Category.comp_id _).symm
  have outer : IsPullback (pullback.fst f g)
      ((pullback.snd f g).toNormalization ≫ (pullback.snd f g).fromNormalization)
      (f.toNormalization ≫ f.fromNormalization) g := by
    rw [toNormalization_fromNormalization, toNormalization_fromNormalization]
    exact IsPullback.of_hasPullback f g
  exact (outer.of_bot (toNormalization_normalizationPullback_fst f g).symm bottom).flip

end AlgebraicGeometry.Scheme.Hom
