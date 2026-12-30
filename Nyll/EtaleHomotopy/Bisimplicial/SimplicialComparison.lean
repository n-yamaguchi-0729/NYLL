/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ResolutionPullback

/-!
# The comparison at the augmentation of the simplicial resolution

The simplicial comparison is constructed using isomorphisms to the
realization of the simplex system. In degree zero this gives exactly
the canonical comparison on constant sheaves.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.SimplexResolution

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X) (R : Ab.{u + 1})

/-- The comparison at the augmentation is given by the constant system. -/
theorem pullbackComparison_zero :
    (pullbackComparison f R).app 0 =
      (sheafOfSystemPullback f Ab.{u + 1}).hom.app ((Functor.const _).obj R) := by
  let S := presheafToSheaf (etaleTopology X) Ab.{u + 1}
  let T := presheafToSheaf (etaleTopology Y) Ab.{u + 1}
  let P := sitePullback f Ab.{u + 1}
  let D := (Functor.const (SimplexCategoryᵒᵖ)ᵒᵖ).obj R
  change T.map (𝟙 _) ≫ (sheafOfSystemPullback f _).hom.app D ≫
    P.map (S.map (𝟙 _)) = _
  erw [T.map_id, S.map_id, P.map_id, Category.id_comp, Category.comp_id]

end EtaleHomotopy.SimplexResolution
