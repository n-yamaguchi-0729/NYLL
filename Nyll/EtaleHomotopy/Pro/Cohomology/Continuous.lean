/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Simplicial
public import Nyll.EtaleHomotopy.Pro.Simplicial.Basic
public import Nyll.EtaleHomotopy.Pro.Extension.NaturalTransformation
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Continuous simplicial cohomology

The filtered colimit of the simplicial cohomology groups of a
pro-simplicial set is functorial on all pro-morphisms. See Friedlander,
*Étale Homotopy of Simplicial Schemes*, Definition 5.1 for the extension
to local coefficients. Here the coefficients are constant.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

variable (M : AddCommGrpCat.{u}) (n : ℕ)

/-- Continuous cohomology with values in abelian groups. The target is
lifted to accommodate the diagram and its slice categories. -/
noncomputable def continuousCohomology :
    (Pro.{w, t} SSet.{u})ᵒᵖ ⥤ AddCommGrpCat.{max w t u} :=
  Pro.extend (simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t})

/-- On a constant system, continuous cohomology recovers ordinary
simplicial cohomology, up to the universe lift. -/
noncomputable def continuousCohomologyConstIso :
    simplicialCohomology.{u} M n ⋙ AddCommGrpCat.uliftFunctor.{max w t} ≅
      (Pro.const.{w, t} SSet.{u}).op ⋙ continuousCohomology M n :=
  Pro.constExtendIso _

/-- Map from a stage to continuous cohomology. -/
noncomputable def cohomologyι (X : Pro.{w, t} SSet.{u}) (i : X.I) :
    AddCommGrpCat.uliftFunctor.{max w t}.obj
      ((simplicialCohomology M n).obj (op (X.diagram.obj i))) ⟶
      (continuousCohomology M n).obj (op X) :=
  Pro.extendι (simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor) X i

/-- With strict representatives, the cohomology map on a stage is the
ordinary pullback followed by the structure map to the colimit. -/
theorem cohomologyι_strict {X Y : Pro.{w, t} SSet.{u}}
    (a : Y.I ⥤ X.I) (φ : a ⋙ X.diagram ⟶ Y.diagram) (j : Y.I) :
    cohomologyι M n Y j ≫ (continuousCohomology M n).map (Pro.strict a φ : X ⟶ Y).op =
      AddCommGrpCat.uliftFunctor.map ((simplicialCohomology M n).map (φ.app j).op) ≫
        cohomologyι M n X (a.obj j) :=
  Pro.extendι_strict (simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor) a φ j

/-- Two strict maps with the same index map and homotopic components
induce the same pullback on continuous cohomology. -/
theorem continuousCohomology_map_eq_of_homotopy {X Y : Pro.{w, t} SSet.{u}}
    (a : Y.I ⥤ X.I) (φ ψ : a ⋙ X.diagram ⟶ Y.diagram)
    (h : ∀ j, SSet.Homotopy (φ.app j) (ψ.app j)) :
    (continuousCohomology M n).map (Pro.strict a φ : X ⟶ Y).op =
      (continuousCohomology M n).map (Pro.strict a ψ : X ⟶ Y).op := by
  refine Pro.extend_hom_ext (simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor) Y fun j ↦ ?_
  refine (cohomologyι_strict M n a φ j).trans ?_
  rw [simplicialCohomology_map_eq_of_homotopy M n (h j)]
  exact (cohomologyι_strict M n a ψ j).symm

end EtaleHomotopy.ProSSet
