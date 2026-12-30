/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cofinality

/-!
# Reindexing along a left adjoint

When the index functor has a right adjoint, the inverse morphism can
itself be chosen strict. The counit gives its comparison transformation.
This is the pro-categorical argument used in Friedlander, *Étale
Homotopy of Simplicial Schemes*, p. 40.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X : Pro.{w, t} C) {J : Type w'} [Category.{t'} J] [IsCofiltered J]
  {a : J ⥤ X.I} {b : X.I ⥤ J} (adj : a ⊣ b)

/-- The right adjoint and counit define a strict map in the reverse direction. -/
def reindexStrictInv : Strict (X.reindex a) X where
  index := b
  map := Functor.whiskerRight adj.counit X.diagram

/-- The composite with the canonical map is given by the transition
maps of the counit, hence induces the identity. -/
theorem reindexHom_strictInv :
    (X.reindexHom a).comp (X.reindexStrictInv adj).toHom = Hom.id X := by
  refine Hom.ext fun i ↦ ?_
  change X.stage (a.obj (b.obj i)) (𝟙 _ ≫ X.diagram.map (adj.counit.app i)) =
    X.stage i (𝟙 _)
  rw [Category.id_comp]
  exact (congrArg (X.stage _) (Category.comp_id _).symm).trans
    (X.stage_refine (adj.counit.app i) (𝟙 _))

/-- The triangle identity gives the other inverse equation after
refinement by the unit. -/
theorem reindexStrictInv_hom :
    (X.reindexStrictInv adj).toHom.comp (X.reindexHom a) = Hom.id (X.reindex a) := by
  refine Hom.ext fun (j : J) ↦ (X.reindex a).stage_eq_iff.mpr ?_
  refine ⟨j, adj.unit.app j, 𝟙 _, ?_⟩
  change X.diagram.map (a.map (adj.unit.app j)) ≫
      X.diagram.map (adj.counit.app (a.obj j)) ≫ 𝟙 _ =
    X.diagram.map (a.map (𝟙 j)) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, ← X.diagram.map_comp]
  exact congrArg (fun u : a.obj j ⟶ a.obj j ↦ X.diagram.map u)
    ((adj.left_triangle_components j).trans (a.map_id j).symm)

/-- If the index functor is a left adjoint, its cofinal inverse is
represented by the strict counit map. -/
theorem reindexInv_eq_strict [a.Initial] :
    X.reindexInv a = (X.reindexStrictInv adj).toHom := by
  apply (X.homReindexEquiv a _).injective
  rw [homReindexEquiv_apply, homReindexEquiv_apply, reindexInv_hom, reindexStrictInv_hom]

end EtaleHomotopy.Pro
