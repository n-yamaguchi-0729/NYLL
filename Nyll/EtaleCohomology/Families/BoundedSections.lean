/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.MethodeDeLa.ZModGeometricFibre
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.GlobalSectionsInvariants
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Sections and finite monodromy

Compute sections of an abelian sheaf represented by morphisms from the
integer sheaf on the unbounded site by evaluating on the final object
of the bounded site. For a finite local system this identifies the
sections with the invariants of the finite monodromy representation.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

variable (B : BigEtaleSite.{u}) (X : B.Scheme)

/-- Sections after passage to a bounded site, evaluated on the identity. -/
def boundedSections (F : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}) :
    (sectionSource X.obj ⟶ F) ≃+
      ((toBoundedSite B X Ab.{u + 1}).obj F).obj.obj (op (SmallEtale.final B X.obj X.property)) :=
  ((smallEtaleConstantAdj X.obj).homAddEquiv (AddCommGrpCat.of (ULift.{u + 1} ℤ)) F).trans
    (AddCommGrpCat.uliftZMultiplesAddEquiv _)

/-- The identification with sections on the bounded site is natural. -/
theorem boundedSections_naturality {F G : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}
    (a : F ⟶ G) (s : sectionSource X.obj ⟶ F) :
    boundedSections B X G (s ≫ a) =
      (((toBoundedSite B X Ab.{u + 1}).map a).hom.app (op (SmallEtale.final B X.obj X.property)))
        (boundedSections B X F s) := by
  let u := smallEtaleConstantAdj X.obj
  change (u.homEquiv _ _ (s ≫ a)) (ULift.up (1 : ℤ)) = _
  rw [Adjunction.homEquiv_naturality_right]
  exact CategoryTheory.comp_apply _ _ _

/-- The condition needed to read an abelian sheaf on the original site
through the finite monodromy equivalence. -/
abbrev IsFiniteSystem (F : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}) :=
  isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
    (SmallEtale.topology B X.obj X.property) ((toBoundedSite B X Ab.{u + 1}).obj F)

variable [ConnectedSpace X.obj] (x : GeometricPoint X.obj)

/-- The finite continuous module associated to a finite local system. -/
abbrev sectionModule {F : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}
    (hF : IsFiniteSystem B X F) :=
  (geometricFibreAbelianEquivalence B X x).functor.obj ⟨_, hF⟩

/-- The invariant part computes global sections, before rationalization. -/
def invariantSections {F : Sheaf X.obj.smallEtaleTopology Ab.{u + 1}}
    (hF : IsFiniteSystem B X F) :
    (sectionSource X.obj ⟶ F) ≃+
      (ContinuousGAddCommGrp.finiteInvariants (EtaleFundamentalGroup X.obj x)).obj
        (sectionModule B X x hF) :=
  (boundedSections B X F).trans
    (((finiteLocallyConstantAbelianSectionsIsoInvariants
        (SmallEtale.topology B X.obj X.property) (SmallEtale.finalIsTerminal B X.obj X.property)
        (EtaleFundamentalGroup X.obj x) (geometricFibreSetEquivalence B X x)).app
      ⟨_, hF⟩).addCommGroupIsoToAddEquiv.symm)

end EtaleCohomology.Families
