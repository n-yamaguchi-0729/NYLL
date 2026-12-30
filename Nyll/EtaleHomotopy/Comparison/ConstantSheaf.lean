/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.ComponentSections
public import Mathlib.CategoryTheory.Sites.LocallyBijective

/-!
# Constant sheaves on the simplicial étale site

The constant presheaf maps to the sheaf of functions on connected
components. This map is locally bijective because every point lies in
a connected open neighborhood. Sheafification gives the identification
naturally in the coefficient group.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable (X : SimplicialObject Scheme.{u}) [LocallyNoetherianLevels X]

/-- Sheaf of functions on components, covariant in the abelian group. -/
def componentSheafFunctor : Ab.{u + 1} ⥤ AbelianSheaf X where
  obj A := ⟨componentSections X A, componentSections_isSheaf X A⟩
  map f :=
    ⟨{ app _ := AddCommGrpCat.ofHom
        { toFun := fun s c ↦ f (s c)
          map_zero' := funext fun _ ↦ map_zero f.hom
          map_add' _ _ := funext fun _ ↦ map_add f.hom _ _ }
       naturality _ _ _ := rfl }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Each coefficient defines a function constant on all components. -/
def constantToComponentSections :
    Functor.const (EtaleOpen X)ᵒᵖ ⟶ componentSheafFunctor X ⋙
      sheafToPresheaf (etaleTopology X) Ab.{u + 1} where
  app _ :=
    { app _ := AddCommGrpCat.ofHom
        { toFun := fun a _ ↦ a
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

variable (A : Ab.{u + 1})

/-- Equality of two constant functions can be tested at each point. -/
theorem constantToComponentSections_isLocallyInjective :
    Presheaf.IsLocallyInjective (etaleTopology X) ((constantToComponentSections X).app A) := by
  refine ⟨fun {U} a b h x ↦ ?_⟩
  refine ⟨U.unop.obj, 𝟙 _, ?_, x, rfl⟩
  exact congrFun h (ConnectedComponents.mk x)

/-- A function on components is constant on the open through each point. -/
theorem constantToComponentSections_isLocallySurjective :
    Presheaf.IsLocallySurjective (etaleTopology X) ((constantToComponentSections X).app A) := by
  refine ⟨fun {U} s x ↦ ?_⟩
  have := ComponentSections.isLocallyNoetherian U
  let V := Scheme.Etale.mk ((componentOpen x).ι ≫ U.hom)
  let g : V ⟶ U.obj := MorphismProperty.Over.homMk (componentOpen x).ι rfl
  refine ⟨V, g, ⟨s (ConnectedComponents.mk x), ?_⟩, ⟨x, mem_connectedComponent⟩, rfl⟩
  funext c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  exact congrArg s (mem_componentOpen_iff.mp y.property).symm

/-- On each étale open a section of the constant sheaf is a function
on the set of connected components, naturally in the abelian group. -/
def constantSheafComponentsIso :
    constantSheaf (etaleTopology X) Ab.{u + 1} ≅ componentSheafFunctor X := by
  let e := Functor.whiskerRight (constantToComponentSections X)
    (presheafToSheaf (etaleTopology X) Ab.{u + 1})
  have : IsIso e := by
    apply (NatTrans.isIso_iff_isIso_app e).mpr
    intro B
    exact ((etaleTopology X).W_iff _).mp
      (((etaleTopology X).W_iff_isLocallyBijective _).mpr
        ⟨constantToComponentSections_isLocallyInjective X B,
          constantToComponentSections_isLocallySurjective X B⟩)
  exact asIso e ≪≫ Functor.isoWhiskerLeft (componentSheafFunctor X)
    (sheafificationNatIso (etaleTopology X) Ab.{u + 1}).symm

/-- The comparison sends sections coming from the presheaf unit to the
corresponding constant functions. -/
@[reassoc]
theorem constantSheafComponentsIso_unit :
    toSheafify (etaleTopology X) ((Functor.const (EtaleOpen X)ᵒᵖ).obj A) ≫
      ((constantSheafComponentsIso X).hom.app A).hom =
        (constantToComponentSections X).app A := by
  let J := etaleTopology X
  let f := (constantToComponentSections X).app A
  let F := (componentSheafFunctor X).obj A
  change toSheafify J _ ≫ sheafifyMap J f ≫ (isoSheafify J F.property).inv = f
  rw [← Category.assoc, ← toSheafify_naturality]
  exact (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (isoSheafify J F.property).hom_inv_id).trans
    (Category.comp_id _))

end EtaleHomotopy
