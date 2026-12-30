/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Sites.AbelianUniverse
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.LerayEdgeInjective
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap

/-!
# Sections on the small étale site

Represent sections by the constant sheaf of integers in the same
universe as the higher direct images. The two operations on sections
below use the canonical pullback comparison for this sheaf.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

/-- The representing object for sections with coefficients in the
object universe of the small étale site. -/
abbrev sectionSource (X : Scheme.{u}) : Sheaf (smallEtaleTopology X) Ab.{u + 1} :=
  (constantSheaf (smallEtaleTopology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

variable {X Y : Scheme.{u}}

/-- Transpose a section under the inverse and direct image adjunction. -/
def pushSection (f : X ⟶ Y) {K : Sheaf (smallEtaleTopology X) Ab.{u + 1}}
    (x : sectionSource X ⟶ K) :
    sectionSource Y ⟶ (smallEtalePushforwardAb f).obj K :=
  (smallEtaleAdjunctionAb f).homEquiv _ _ ((smallEtalePullbackAbConstantIso f).hom.app _ ≫ x)

/-- Restrict a section along a morphism of schemes. -/
def pullSection (f : X ⟶ Y) {K : Sheaf (smallEtaleTopology Y) Ab.{u + 1}}
    (x : sectionSource Y ⟶ K) :
    sectionSource X ⟶ (smallEtalePullbackAb f).obj K :=
  (smallEtalePullbackAbConstantIso f).inv.app _ ≫ (smallEtalePullbackAb f).map x

end EtaleCohomology.Families
