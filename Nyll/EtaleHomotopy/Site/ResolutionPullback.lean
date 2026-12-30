/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SystemComparison
public import Nyll.EtaleHomotopy.Site.SystemChains
public import Nyll.EtaleHomotopy.Site.SheafResolution
public import Nyll.EtaleHomotopy.Site.SiteExact

/-!
# The comparison of simplex resolutions under change of base

The maps of the resolution are obtained by applying the natural
base-change isomorphism of coefficient systems. All the terms are
carried isomorphically onto their pullbacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexResolution

noncomputable section

variable (X : SimplicialObject Scheme.{u}) (R : Ab.{u + 1})

/-- Realization of the fixed diagram gives the sheafified chain object. -/
def systemSheafIso (n : ℕ) :
    (sheafOfSystem X Ab.{u + 1}).obj (system R n) ≅ (sheafTower X R).obj n :=
  (presheafToSheaf (etaleTopology X) Ab.{u + 1}).mapIso (augmentedSystemIso R X n)

/-- Compatibility with the boundaries of the system. -/
theorem systemSheafIso_naturality (n : ℕ) :
    (sheafOfSystem X Ab.{u + 1}).map (boundary R n) ≫ (systemSheafIso X R n).hom =
      (systemSheafIso X R (n + 1)).hom ≫ (sheafTower X R).d n := by
  let S := presheafToSheaf (etaleTopology X) Ab.{u + 1}
  exact (S.map_comp _ _).symm.trans
    ((congrArg S.map (augmentedSystemIso_naturality R X n)).trans (S.map_comp _ _))

variable {X R} {Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X)

/-- The comparison of exact towers attached to a morphism of simplicial schemes. -/
def pullbackComparison (R : Ab.{u + 1}) :
    (sheafTower X R).Comparison (sheafTower Y R) (sitePullback f Ab.{u + 1}) :=
  ExactTower.Comparison.ofSystem (sheafOfSystemPullback f Ab.{u + 1})
    (system R) (boundary R) (systemSheafIso X R) (systemSheafIso Y R)
    (systemSheafIso_naturality X R) (systemSheafIso_naturality Y R)

instance (n : ℕ) : IsIso ((pullbackComparison f R).app n) := by
  change IsIso ((systemSheafIso Y R n).inv ≫
    (sheafOfSystemPullback f Ab.{u + 1}).hom.app (system R n) ≫
      (sitePullback f Ab.{u + 1}).map (systemSheafIso X R n).hom)
  infer_instance

end

end SimplexResolution

end EtaleHomotopy
