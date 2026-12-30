/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.RestrictionInjective
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Exactness of extension from a level

The left adjoint to restriction preserves cokernels by adjunction and
monomorphisms by its pointwise computation. Hence it is exact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J] [∀ i j : J, Finite (i ⟶ j)]

open CategoryTheory.Limits

variable (X : J ⥤ Scheme.{u}) (n : J)
  (C : Type*) [Category* C] [Abelian C] [HasColimitsOfSize.{u, u + 1} C]
  [HasSheafify (etaleTopology X) C] [HasSheafify (X.obj n).smallEtaleTopology C]

instance : (leftExtension X n C).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (leftExtension X n C)
  exact Functor.additive_of_preservesBinaryBiproducts _

instance [AB5OfSize.{u, u + 1} C] : PreservesFiniteLimits (leftExtension X n C) := by
  have := (leftExtension X n C).preservesHomology_of_preservesMonos_and_cokernels
  exact Functor.preservesFiniteLimits_of_preservesHomology _

end EtaleHomotopy
