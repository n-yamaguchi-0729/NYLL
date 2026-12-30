/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.RestrictionInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Algebra.Homology.Additive

/-!
# Resolution on each simplicial level

The same injective resolution can be used simultaneously on the
simplicial scheme and on every one of its levels. This is the first
step of Friedlander, Proposition 2.4.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits

noncomputable section

/-- Applying an exact functor that preserves injectives to an injective
resolution. -/
def mapResolution {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (L : A ⥤ B) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [L.PreservesInjectiveObjects] {F : A} (I : InjectiveResolution F) :
    InjectiveResolution (L.obj F) where
  cocomplex := (L.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  injective n := L.injective_obj _
  ι := (HomologicalComplex.singleMapHomologicalComplex L (.up ℕ) 0).inv.app F ≫
    (L.mapHomologicalComplex (.up ℕ)).map I.ι
  quasiIso := by infer_instance

variable {X : SimplicialObject Scheme.{u}} {F : Sheaf (etaleTopology X) Ab.{u + 1}}

/-- Restriction of an injective resolution of abelian sheaves to a level. -/
abbrev restrictResolution (I : InjectiveResolution F) (n : SimplexCategoryᵒᵖ) :
    InjectiveResolution ((restrictSheaf X n Ab.{u + 1}).obj F) :=
  mapResolution (restrictSheaf X n Ab.{u + 1}) I

/-- Terms of the restricted resolution are precisely the restricted terms. -/
theorem restrictResolution_obj (I : InjectiveResolution F) (n : SimplexCategoryᵒᵖ)
    (k : ℕ) :
    (restrictResolution I n).cocomplex.X k =
      (restrictSheaf X n Ab.{u + 1}).obj (I.cocomplex.X k) := rfl

end

end EtaleHomotopy
