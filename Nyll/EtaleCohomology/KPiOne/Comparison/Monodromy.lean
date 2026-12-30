/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.RepresentationStalk
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.GlobalSectionsInvariants
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.AbelianWeakSerre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.DenseSubsite
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Monodromy of finite locally constant abelian sheaves

We restrict the equivalence of the two small étale sites to finite locally
constant sheaves, then apply the canonical geometric fibre equivalence.
The fibre of the resulting action is the stalk. Its invariants are the
global sections, naturally in the sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isWeakSerreClass_isFiniteLocallyConstantAbelianSheaf

/-- The coefficient category in Achinger's Definition 4.1, as a full
subcategory of abelian sheaves on the small étale site. -/
abbrev Coeff (X : Scheme.{u}) :=
  (isFiniteLocallyConstantAbelianSheaf.{u, u + 1, 0} X.smallEtaleTopology).FullSubcategory

/-- Restriction of a finite locally constant abelian sheaf to the bounded small site. -/
def boundedEquiv (B : BigEtaleSite.{u}) (X : B.Scheme) :
    Coeff X.obj ≌ (isFiniteLocallyConstantAbelianSheaf.{u, u + 1, u + 1}
      (SmallEtale.topology B X.obj X.property)).FullSubcategory :=
  (SmallEtale.sheafEquiv B X.obj X.property AddCommGrpCat.{u + 1}).symm.congrFullSubcategory
    (by
      funext F
      exact propext (SmallEtale.isFiniteLocallyConstant_abelian_iff_toEtaleSite B X.obj
        X.property F).symm)

variable {X : Scheme.{u}} [ConnectedSpace X] (x : GeometricPoint X)

/-- The finite discrete action of `π₁(X,x)` attached to a finite locally
constant abelian sheaf by the geometric fibre functor. -/
def monodromy :
    Coeff X ≌ (ContinuousGAddCommGrp.isFinite.{u + 1, u + 1}
      (EtaleFundamentalGroup X x)).FullSubcategory :=
  let B := BigEtaleSite.containing X
  let S : B.Scheme := ⟨X, BigEtaleSite.contains_containing X⟩
  (boundedEquiv B S).trans (canonicalFiniteLocallyConstantAbelianSheafEquivalence B S x)

/-- Forgetting the action recovers the geometric stalk at `x`. -/
def stalkIsoMonodromy :
    let B := BigEtaleSite.containing X
    let S : B.Scheme := ⟨X, BigEtaleSite.contains_containing X⟩
    (boundedEquiv B S).functor ⋙ ObjectProperty.ι _ ⋙
        abelianEtaleStalkFunctor.{u, u + 1} B X S.property x ≅
      (monodromy x).functor ⋙ ObjectProperty.ι _ ⋙
        ContinuousGAddCommGrp.forget (EtaleFundamentalGroup X x) :=
  let B := BigEtaleSite.containing X
  let S : B.Scheme := ⟨X, BigEtaleSite.contains_containing X⟩
  Functor.isoWhiskerLeft (boundedEquiv B S).functor
    (finiteLocallyConstantAbelianStalkIso B S (Iso.refl (finiteEtaleFiberFunctor x)))

/-- The invariants of the geometric stalk are the global sections. -/
def invariantsIsoSections :
    (monodromy x).functor ⋙ ContinuousGAddCommGrp.finiteInvariants (EtaleFundamentalGroup X x) ≅
      ObjectProperty.ι _ ⋙ sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⋙
        (evaluation _ _).obj (op (etaleSiteTerminal X)) :=
  let B := BigEtaleSite.containing X
  let S : B.Scheme := ⟨X, BigEtaleSite.contains_containing X⟩
  Functor.isoWhiskerLeft (boundedEquiv B S).functor
    (finiteLocallyConstantAbelianSectionsIsoInvariants (SmallEtale.topology B X S.property)
      (SmallEtale.finalIsTerminal B X S.property) (EtaleFundamentalGroup X x)
      (canonicalFiniteLocallyConstantSetsEquivalence B S x))

end AlgebraicGeometry.EtaleKPiOne
