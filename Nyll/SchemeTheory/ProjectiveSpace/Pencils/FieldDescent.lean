/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcAffine

/-!
# Descent along scalar extension of a scheme

The parameter curve and the family need properties reflected by extension
of the coefficient field. These statements apply to an arbitrary choice
of Cartesian square, including one obtained by passage to a finite stage.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SmoothPencil

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y X₀ Y₀ : Scheme.{u}} {x : X ⟶ X₀} {p : X ⟶ Spec (.of K)}
    {f : X₀ ⟶ Spec (.of k)}
    (sx : IsPullback x p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))

/-- An extension of fields induces an fpqc morphism of spectra. -/
theorem fpqc_spec (k K : Type u) [Field k] [Field K] [Algebra k K] :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap k K))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact ⟨h.symm, inferInstance⟩

include sx

/-- The projection back to a field of definition is fpqc. -/
theorem fpqc_projection :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u}) x :=
  ⟨⟨MorphismProperty.of_isPullback (P := @Surjective) sx.flip (fpqc_spec k K).1.1,
    MorphismProperty.of_isPullback (P := @Flat) sx.flip (fpqc_spec k K).1.2⟩,
    MorphismProperty.of_isPullback (P := @QuasiCompact) sx.flip (fpqc_spec k K).2⟩

/-- Affineness of a model can be checked over an extension field. -/
theorem affine_of_scalar_extension [IsAffine X] : IsAffine X₀ := by
  have : IsAffineHom f :=
    MorphismProperty.of_isPullback_of_descendsAlong sx.flip (fpqc_spec k K) inferInstance
  exact isAffine_of_isAffineHom f

variable {y : Y ⟶ Y₀} {g : Y ⟶ X} {g₀ : Y₀ ⟶ X₀}

/-- An open immersion remains an open immersion on any model of the morphism. -/
theorem open_of_scalar_extension (sy : IsPullback y g g₀ x) [IsOpenImmersion g] :
    IsOpenImmersion g₀ :=
  MorphismProperty.of_isPullback_of_descendsAlong sy.flip (fpqc_projection sx) inferInstance

/-- Properness and smoothness of a family descend simultaneously. -/
theorem proper_smooth_of_scalar_extension (sy : IsPullback y g g₀ x) [IsProper g] [Smooth g] :
    IsProper g₀ ∧ Smooth g₀ := by
  have := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong sy.flip (fpqc_projection sx) inferInstance,
    MorphismProperty.of_isPullback_of_descendsAlong sy.flip (fpqc_projection sx) inferInstance⟩

end AlgebraicGeometry.SmoothPencil
