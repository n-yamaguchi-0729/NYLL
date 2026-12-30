/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Strict
public import Mathlib.CategoryTheory.Limits.Final.Type

/-!
# Cofinal change of index

A change of index along an initial functor is invertible for inverse
systems. Such changes are also called cofinal reindexings. The proof uses
the bijection on compatible families, and works even for a change in
the universe of the index.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X : Pro.{w, t} C) {J : Type w'} [Category.{t'} J] [IsCofiltered J] (a : J ⥤ X.I)

/-- The pro-morphism induced by restriction to a diagram of indices. -/
def reindexHom : X.Hom (X.reindex a) :=
  (Strict.mk a (𝟙 (a ⋙ X.diagram))).toHom

/-- Postcomposing with the change of index just restricts the family. -/
@[simp]
theorem comp_reindexHom_app {Z : Pro.{w'', t''} C} (f : Z.Hom X) (j : J) :
    (f.comp (X.reindexHom a)).app j = f.app (a.obj j) :=
  Z.post_id _

variable [a.Initial]

/-- Maps into an inverse system are determined freely and uniquely by
their restrictions along an initial functor. -/
noncomputable def homReindexEquiv (Z : Pro.{w'', t''} C) :
    Z.Hom X ≃ Z.Hom (X.reindex a) :=
  (homEquivSections Z X).trans <|
    (a.sectionsEquivOfInitial (X.diagram ⋙ Z.toFunctor)).trans
      (homEquivSections Z (X.reindex a)).symm

/-- The change of index equivalence is postcomposition by the canonical map. -/
theorem homReindexEquiv_apply (Z : Pro.{w'', t''} C) (f : Z.Hom X) :
    X.homReindexEquiv a Z f = f.comp (X.reindexHom a) :=
  Hom.ext fun j ↦ (X.comp_reindexHom_app a f j).symm

/-- Inverse morphism to a cofinal reindexing. -/
noncomputable def reindexInv : (X.reindex a).Hom X :=
  (X.homReindexEquiv a _).symm (Hom.id _)

/-- Restricting the inverse recovers the identity. -/
@[simp]
theorem reindexInv_hom : (X.reindexInv a).comp (X.reindexHom a) = Hom.id _ := by
  rw [← homReindexEquiv_apply]
  exact (X.homReindexEquiv a _).apply_symm_apply _

/-- A cofinal reindexing followed by its inverse is the identity. -/
@[simp]
theorem reindexHom_inv : (X.reindexHom a).comp (X.reindexInv a) = Hom.id _ := by
  apply (X.homReindexEquiv a _).injective
  rw [homReindexEquiv_apply, homReindexEquiv_apply, Hom.assoc, reindexInv_hom,
    Hom.comp_id, Hom.id_comp]

end EtaleHomotopy.Pro
