/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reindex
public import Mathlib.CategoryTheory.Filtered.Final

/-!
# Isomorphisms from cofinal reindexing

Friedlander, *Étale Homotopy of Simplicial Schemes*, p. 36. We use the
mathlib convention that a left final functor is called `Initial`.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X : Pro.{w, t} C) {J : Type w} [Category.{t} J] [IsCofiltered J] (a : J ⥤ X.I)

/-- The canonical map of an inverse system to a cofinal subsystem is an isomorphism. -/
noncomputable def reindexIso [a.Initial] : X ≅ X.reindex a where
  hom := X.reindexHom a
  inv := X.reindexInv a
  hom_inv_id := X.reindexHom_inv a
  inv_hom_id := X.reindexInv_hom a

/-- The isomorphism is induced in the forward direction by the strict
map with identity components. -/
@[simp]
theorem reindexIso_hom [a.Initial] :
    (X.reindexIso a).hom = (strict a (𝟙 (a ⋙ X.diagram)) : X ⟶ X.reindex a) := rfl

instance [a.Initial] : IsIso (X := X) (Y := X.reindex a) (X.reindexHom a) :=
  (X.reindexIso a).isIso_hom

/-- For a thin index category, it suffices to find a refinement of each
object in the image of the index functor. -/
noncomputable def reindexIsoOfCofinal [Quiver.IsThin X.I]
    (h : ∀ i, ∃ j, Nonempty (a.obj j ⟶ i)) : X ≅ X.reindex a := by
  letI : a.Initial := a.initial_of_exists_of_isCofiltered h
    fun {_} {j} _ _ ↦ ⟨j, 𝟙 _, Subsingleton.elim _ _⟩
  exact X.reindexIso a

end EtaleHomotopy.Pro
