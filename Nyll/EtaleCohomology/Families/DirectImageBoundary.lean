/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.BaseChangeBoundary
public import Nyll.EtaleCohomology.Families.EdgeMap

/-!
# Connecting maps with right derived endpoints

The delta functor and the family of right derived functors have the same
components. Identify their connecting maps on the small étale site once,
before using them for the two sides of a base change square.
-/

public section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

/-- Connecting morphism of a direct image on abelian sheaves,
with source and target expressed by the right derived functors. -/
noncomputable abbrev derivedBoundary
    {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {L : GrothendieckTopology D}
    [HasSheafify J Ab.{u + 1}] [HasSheafify L Ab.{u + 1}]
    [EnoughInjectives (Sheaf J Ab.{u + 1})]
    (F : Sheaf J Ab.{u + 1} ⥤ Sheaf L Ab.{u + 1}) [F.Additive]
    {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ) :
    (F.rightDerived n).obj S.X₃ ⟶ (F.rightDerived (n + 1)).obj S.X₁ :=
  (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives F).δ hS n

-- Use the finite limits of the regular category of abelian groups, as
-- in the construction of the connecting maps in the original square.
attribute [local instance high] CategoryTheory.Regular.toHasFiniteLimits
attribute [local instance high] smallEtaleAbSheaf_enoughInjectives

/-- The connecting map for the small étale site is the specialization
of the one for sheaves on two sites. -/
theorem derivedBoundary_eq_directImageδ {X Y : Scheme.{u}} (g : X ⟶ Y)
    {S : ShortComplex (Sheaf (smallEtaleTopology X) Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ) :
    derivedBoundary (smallEtalePushforwardAb g) hS n = directImageδ g hS n :=
  rfl

end EtaleCohomology.Families
