/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.RowResolution
public import Nyll.EtaleHomotopy.Site.InverseImage
public import Nyll.EtaleHomotopy.Site.TowerComparison

/-!
# Pullback of the horizontal resolution

The systems of chains are independent of the bisimplicial scheme.
Their associated sheaves are identified by the base change for
systems, compatibly with both boundaries and augmentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.Bisimplicial

open SimplexResolution

variable {X Y : Index ⥤ Scheme.{u}} (f : Y ⟶ X) (R : Ab.{u + 1})

/-- Comparison of the horizontal towers, including the augmentation. -/
def rowComparison :
    (rowResolution X R).Comparison (rowResolution Y R) (inverseImage f) where
  app n := (sheafOfSystemPullback f Ab.{u + 1}).hom.app (horizontal.obj (system R n))
  comm n := (sheafOfSystemPullback f Ab.{u + 1}).hom.naturality
    (horizontal.map (boundary R n))

instance (n : ℕ) : IsIso ((rowComparison f R).app n) := by
  change IsIso ((sheafOfSystemPullback f Ab.{u + 1}).hom.app (horizontal.obj (system R n)))
  infer_instance

/-- Pullback at the augmentation is the comparison for the constant system. -/
theorem rowComparison_zero :
    (rowComparison f R).app 0 =
      (sheafOfSystemPullback f Ab.{u + 1}).hom.app ((Functor.const _).obj R) := rfl

end EtaleHomotopy.Bisimplicial
