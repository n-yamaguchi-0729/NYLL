/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Nyll.EtaleHomotopy.Site.PresheafResolution
public import Nyll.EtaleHomotopy.Site.SimplexSystem

/-!
# The simplex chains as systems of coefficients

Before sheafification every term of the resolution, including its
augmentation, is the pullback of one fixed system on the simplex
category. This description is independent of the simplicial scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexResolution

noncomputable section

variable (R : Ab.{u + 1}) (X : SimplicialObject Scheme.{u})

/-- Precomposition with projection recovers the presheaf tower. -/
def augmentedSystemIso (n : ℕ) :
    (EtaleOpen.projection X).op ⋙ system R n ≅ augmented X R n := Iso.refl _

theorem augmentedSystemIso_naturality (n : ℕ) :
    Functor.whiskerLeft (EtaleOpen.projection X).op (boundary R n) ≫
      (augmentedSystemIso R X n).hom =
        (augmentedSystemIso R X (n + 1)).hom ≫ d X R n := by
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end

end SimplexResolution

end EtaleHomotopy
