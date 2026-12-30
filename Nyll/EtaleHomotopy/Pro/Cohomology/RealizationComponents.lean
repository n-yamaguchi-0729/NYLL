/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Components
public import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Components of the realization unit

A point of the realization lies in the image of a standard simplex, so
it can be joined to the image of a vertex. Conversely, the map to the
discrete set of components of the original simplicial set separates
vertices belonging to different components.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable (X : SSet.{u})

/-- Every point of the realization is in the image of a standard simplex. -/
theorem exists_simplex_realization (p : |X|) :
    ∃ (n : SimplexCategory) (σ : SSet.stdSimplex.obj n ⟶ X) (q : |SSet.stdSimplex.obj n|),
      SSet.toTop.map σ q = p := by
  obtain ⟨j, q, h⟩ := Types.jointly_surjective _ (isColimitOfPreserves
    (SSet.toTop ⋙ forget TopCat) (Functor.Elements.isColimitUliftYonedaCocone.{u} X)) p
  exact ⟨j.unop.obj.unop, (Functor.Elements.uliftYonedaCocone X).ι.app j, q, h⟩

private theorem injective_mapπ₀_unit :
    Function.Injective (SSet.mapπ₀ (sSetTopAdj.unit.app X)) := by
  let D := TopCat.discrete.obj X.π₀
  let e := TopCat.toSSetIsoConst D
  let a := π₀ConstAdjunction.homEquiv X X.π₀ (𝟙 _)
  let b := (sSetTopAdj.homEquiv X D).symm (a ≫ e.inv)
  let r := (π₀ConstAdjunction.homEquiv (TopCat.toSSet.obj |X|) X.π₀).symm
    (TopCat.toSSet.map b ≫ e.hom)
  have hr : SSet.π₀Functor.map (sSetTopAdj.unit.app X) ≫ r = 𝟙 _ := by
    apply (π₀ConstAdjunction.homEquiv X X.π₀).injective
    erw [π₀ConstAdjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
      ← Category.assoc, ← sSetTopAdj.homEquiv_unit, Equiv.apply_symm_apply,
      Category.assoc, e.inv_hom_id, Category.comp_id]
    rfl
  exact Function.LeftInverse.injective (g := r) (fun x ↦ ConcreteCategory.congr_hom hr x)

private theorem surjective_mapπ₀_unit :
    Function.Surjective (SSet.mapπ₀ (sSetTopAdj.unit.app X)) := by
  intro c
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨p, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective z
  obtain ⟨n, σ, q, rfl⟩ := exists_simplex_realization X p
  let Y := SSet.stdSimplex.{u}.obj n
  let x : Y _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ n 0)
  let _ : PathConnectedSpace |Y| :=
    (TopCat.homeoOfIso (SSet.toTopSimplex.app n)).symm.pathConnectedSpace
  refine ⟨SSet.mapπ₀ σ (SSet.π₀.mk x), ?_⟩
  erw [← SSet.mapπ₀_comp_apply, sSetTopAdj.unit.naturality σ, SSet.mapπ₀_comp_apply]
  have h : SSet.mapπ₀ (sSetTopAdj.unit.app Y) (SSet.π₀.mk x) =
      SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm q) := by
    exact @Subsingleton.elim (TopCat.toSSet.obj |Y|).π₀ _ _ _
  erw [h]
  rfl

/-- The realization–singular unit induces an isomorphism on components. -/
instance isIso_mapπ₀_realizationUnit : IsIso (SSet.π₀Functor.map (sSetTopAdj.unit.app X)) :=
  (CategoryTheory.isIso_iff_bijective _).mpr ⟨injective_mapπ₀_unit X, surjective_mapπ₀_unit X⟩

end EtaleHomotopy
