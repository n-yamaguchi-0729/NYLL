/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SimplexSystem
public import Nyll.EtaleHomotopy.Site.Whole
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# The presheaf resolution by standard simplices

Associate the augmented chains of the simplex of degree `m` to any
object of the étale site in level `m`. Only the simplex operator of
an arrow affects this construction. The objectwise calculation gives
an exact resolution of the constant presheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexResolution

noncomputable section

variable (X : SimplicialObject Scheme.{u}) (R : Ab.{u + 1})

/-- The functor taking a simplicial étale open to the chains of its
corresponding simplex. -/
abbrev diagram : (EtaleOpen X)ᵒᵖ ⥤ ChainComplex Ab.{u + 1} ℕ :=
  (EtaleOpen.projection X).leftOp ⋙ SSet.stdSimplex.{0} ⋙
    (SSet.chainComplexFunctor.{0} Ab.{u + 1}).obj R

/-- The presheaf of chains of a given degree. -/
abbrev term (n : ℕ) : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1} :=
  diagram X R ⋙ HomologicalComplex.eval _ _ n

/-- The augmentation of the presheaf of vertices. -/
def ε : term X R 0 ⟶ (Functor.const _).obj R :=
  Functor.whiskerLeft (EtaleOpen.projection X).op (boundary R 0)

/-- The augmented chain objects, starting in degree zero with the
constant presheaf. -/
def augmented (i : ℕ) : (EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1} :=
  (EtaleOpen.projection X).op ⋙ system R i

/-- The augmentation and successive chain differentials. -/
def d (i : ℕ) : augmented X R (i + 1) ⟶ augmented X R i :=
  Functor.whiskerLeft (EtaleOpen.projection X).op (boundary R i)

/-- The exact augmented resolution in presheaves. -/
def presheafTower : ExactTower ((EtaleOpen X)ᵒᵖ ⥤ Ab.{u + 1}) :=
  (systemTower R).map ((Functor.whiskeringLeft _ _ _).obj (EtaleOpen.projection X).op)

theorem d_d (i : ℕ) : d X R (i + 1) ≫ d X R i = 0 :=
  (presheafTower X R).zero i

theorem exact (i : ℕ) : (ShortComplex.mk _ _ (d_d X R i)).Exact :=
  (presheafTower X R).exact i

end

end SimplexResolution

end EtaleHomotopy
