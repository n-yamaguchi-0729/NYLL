/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.AugmentationZero
public import Nyll.EtaleHomotopy.Descent.EtaleDelta
public import Nyll.EtaleHomotopy.Descent.SheafDeltaIso
public import Nyll.EtaleHomotopy.Site.ReindexCohomology

/-!
# Descent along the diagonal augmentation

Friedlander, Proposition 3.7. The diagonal of a simplicial hypercover
induces an isomorphism in étale cohomology for every abelian sheaf on
the base. The forward map in every degree is the original pullback,
and the isomorphism respects the long exact sequences in the sheaf.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)

attribute [local instance high] abelianSheafHasExt

/-- The cohomology of the inverse image is universal in the sheaf on the base. -/
theorem augmentation_isUniversal : (pullbackDelta U.augmentation).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ (fun n I _ ↦ U.augmentation_acyclic I n)

/-- Friedlander 3.7 as an isomorphism of δ-functors on abelian sheaves. -/
def augmentationDeltaIso :
    Resolution.sheafDelta (etaleTopology X) ≅ pullbackDelta U.augmentation := by
  have h : ∀ F, IsIso ((cohomologyPullback U.augmentation 0).app F) :=
    U.augmentation_pullback_zero
  have : IsIso (cohomologyPullback U.augmentation 0) := NatIso.isIso_of_isIso_app _
  exact Resolution.sheafDeltaIso (hE := U.augmentation_isUniversal) (inverseImage U.augmentation)
    (cohomologyPullback U.augmentation) (fun hS n ↦ cohomologyPullback_δ U.augmentation hS n)

/-- Pullback along the diagonal augmentation in any degree, natural in coefficients. -/
def augmentationCohomologyIso (n : ℕ) :
    cohomology X n ≅ inverseImage U.augmentation ⋙ cohomology U.diagonal n :=
  Resolution.sheafDeltaIsoApp (inverseImage U.augmentation) U.augmentationDeltaIso n
    (cohomologyPullback U.augmentation n) (fun _ ↦ rfl)

/-- The comparison is induced by the augmentation itself. -/
theorem augmentationCohomologyIso_hom (n : ℕ) :
    (U.augmentationCohomologyIso n).hom = cohomologyPullback U.augmentation n := rfl

/-- The original cohomological pullback along a hypercover is invertible. -/
theorem isIso_cohomologyPullback (n : ℕ) : IsIso (cohomologyPullback U.augmentation n) :=
  (U.augmentationCohomologyIso n).isIso_hom

end EtaleHomotopy.SimplicialHypercover
