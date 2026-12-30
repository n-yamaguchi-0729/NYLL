/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.LeftExtensionExact
public import Nyll.EtaleHomotopy.Site.LevelCohomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction

/-!
# The Ext groups contributed by one level

The two exact adjoint functors of extension and restriction give
an Ext adjunction. Ext from the extended constant integer sheaf
therefore computes ordinary étale cohomology at that level.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian

noncomputable section

variable (X : SimplicialObject Scheme.{u}) (n : SimplexCategoryᵒᵖ)

/-- Extension from a level of the constant sheaf of integers. -/
abbrev extendedIntegers : AbelianSheaf X :=
  (leftExtension X n Ab.{u + 1}).obj
    ((constantSheaf (X.obj n).smallEtaleTopology Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} ℤ)))

variable {X}

/-- The Ext groups identifying the terms of the first page in
Friedlander's Proposition 2.4. -/
def extensionCohomologyEquiv (F : AbelianSheaf X) (t : ℕ) :
    Ext.{u + 1} (extendedIntegers X n) F t ≃+
      ((restrictSheaf X n Ab.{u + 1}).obj F).H.{u + 1} t :=
  (restrictionLeftAdjunction X n Ab.{u + 1}).extEquiv

/-- The adjunction isomorphism respects coefficient morphisms. -/
theorem extensionCohomologyEquiv_naturality {F G : AbelianSheaf X}
    (g : F ⟶ G) (t : ℕ) (x : Ext.{u + 1} (extendedIntegers X n) F t) :
    extensionCohomologyEquiv n G t (x.comp (Ext.mk₀ g) (add_zero t)) =
      Sheaf.H.map ((restrictSheaf X n Ab.{u + 1}).map g) t
        (extensionCohomologyEquiv n F t x) :=
  (restrictionLeftAdjunction X n Ab.{u + 1}).extEquiv_naturality_right₀ x g

end

end EtaleHomotopy
