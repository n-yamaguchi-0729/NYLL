/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Restriction

/-!
# Isomorphisms of diagrams over a fixed base

A pro-isomorphism over the base restricts to an isomorphism of the
corresponding diagrams in the slice. In particular the construction is
independent, up to canonical isomorphism, of the stage representing the
structure class.
-/

@[expose] public section

open CategoryTheory

universe w t v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C}

variable {X Y : Pro.{w, t} C} {i : X.I} {j : Y.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S}

/-- The inverse isomorphism respects the same base. -/
theorem inv_over (e : X ≅ Y) (h : e.hom.pull (Y.stage j b) = X.stage i a) :
    e.inv.pull (X.stage i a) = Y.stage j b := by
  rw [← h, ← Hom.comp_pull]
  change (e.inv ≫ e.hom).pull _ = _
  rw [e.inv_hom_id]
  exact Hom.id_pull _

/-- Restriction of an isomorphism of pro-objects over the fixed base. -/
noncomputable def restrictIso (e : X ≅ Y) (h : e.hom.pull (Y.stage j b) = X.stage i a) :
    overStage X a ≅ overStage Y b where
  hom := restrict e.hom h
  inv := restrict e.inv (inv_over e h)
  hom_inv_id := by
    rw [← restrict_comp]
    generalize_proofs hp
    revert hp
    rw [e.hom_inv_id]
    intro hp
    exact restrict_id a
  inv_hom_id := by
    rw [← restrict_comp]
    generalize_proofs hp
    revert hp
    rw [e.inv_hom_id]
    intro hp
    exact restrict_id b

/-- Restriction carries isomorphisms to isomorphisms. -/
instance (f : X ⟶ Y) [IsIso f] (h : f.pull (Y.stage j b) = X.stage i a) :
    IsIso (restrict f h) :=
  (restrictIso (asIso f) h).isIso_hom

end EtaleHomotopy.Pro.Slice
