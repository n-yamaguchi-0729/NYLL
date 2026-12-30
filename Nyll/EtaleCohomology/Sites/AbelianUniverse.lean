/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleCoefficientLift

/-!
# The two coefficient universes for abelian étale sheaves

The original cohomology groups use the morphism universe of the site.
Derived direct images and the duality comparison use the object universe.
These instances fix the universe of Ext in each case. They are active
only when the corresponding scope is opened.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace EtaleCohomology.Sites.AbelianUniverse

/-- Sheafification with coefficients in the object universe of the site. -/
scoped instance sheafification (X : Scheme.{u}) :
    HasSheafify X.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  etaleSheaves_hasSheafify_of_univLE.{u, u + 1} X

/-- Ext in the object universe, used by direct images. -/
scoped instance (priority := high) objectExt (X : Scheme.{u}) :
    HasExt.{u + 1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) := by
  have : IsGrothendieckAbelian.{u + 1}
      (Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :=
    isGrothendieckAbelian_sheaf_smallEtale_objectUniverse X
  exact IsGrothendieckAbelian.hasExt _

/-- Ext in the morphism universe, used by the original cohomology groups. -/
scoped instance (priority := high) morphismExt (X : Scheme.{u}) :
    HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  @IsGrothendieckAbelian.hasExt.{u, u + 1, u + 1}
    (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ _
    (Scheme.isGrothendieckAbelian_sheaf_smallEtaleTopology.{u, u + 1, u} X AddCommGrpCat.{u})

end EtaleCohomology.Sites.AbelianUniverse
