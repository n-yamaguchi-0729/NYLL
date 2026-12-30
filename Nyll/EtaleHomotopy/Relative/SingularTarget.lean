/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Pairs
public import Nyll.EtaleHomotopy.Relative.SingularCylinder

/-!
# Replacing the target of a pair by the singular realization

The replacement of the target uses the unit, leaving the source
unchanged. It is a functor on pointed pairs preserving homotopies.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedPair

open Coskeleton

variable {A B : PointedPair.{u}}

/-- The source mapped into the singular realization of the target. -/
def singularTarget (A : PointedPair.{u}) : PointedPair.{u} :=
  Arrow.mk (A.hom ≫ singularUnit.app A.right)

/-- Naturality of the replacement of the target of a pair. -/
def singularSquare (a : A ⟶ B) : A.singularTarget ⟶ B.singularTarget :=
  Arrow.homMk a.left (singularRealization.map a.right) (by
    change a.left ≫ B.hom ≫ singularUnit.app B.right =
      (A.hom ≫ singularUnit.app A.right) ≫ singularRealization.map a.right
    rw [← Category.assoc, Arrow.w, Category.assoc, Category.assoc]
    exact congrArg (A.hom ≫ ·) (singularUnit.naturality a.right))

/-- Functorial replacement of the target. -/
def singularTargets : PointedPair.{u} ⥤ PointedPair.{u} where
  obj A := A.singularTarget
  map a := singularSquare a
  map_id A := Arrow.hom_ext _ _ rfl (singularRealization.map_id A.right)
  map_comp a b := Arrow.hom_ext _ _ rfl (singularRealization.map_comp a.right b.right)

/-- The unit on targets defines a natural square. -/
def toSingularTarget : 𝟭 PointedPair.{u} ⟶ singularTargets where
  app A := Arrow.homMk (𝟙 A.left) (singularUnit.app A.right) (Category.id_comp _)
  naturality _ _ a := Arrow.hom_ext _ _ ((Category.comp_id a.left).trans
    (Category.id_comp a.left).symm) (singularUnit.naturality a.right)

/-- Homotopies of pairs remain compatible after replacing the target. -/
def Homotopy.singularTarget {a b : A ⟶ B} (H : Homotopy a b) :
    Homotopy (singularSquare a) (singularSquare b) where
  source := H.source
  target := H.target.singular
  w := by
    change H.source.hom.h ≫ B.hom.right ≫ (singularUnit.app B.right).right =
      (A.hom.right ≫ (singularUnit.app A.right).right) ▷ Δ[1] ≫ H.target.singular.hom.h
    rw [← Category.assoc, H.w, Category.assoc, comp_whiskerRight,
      Category.assoc, H.target.singularUnit_singular]

end EtaleHomotopy.PointedPair
