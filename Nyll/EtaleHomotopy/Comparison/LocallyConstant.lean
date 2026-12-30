/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.StageCohomology

/-!
# The comparison for all locally constant abelian sheaves

For a connected locally noetherian simplicial scheme, choose a rigid
stage presentation for each locally constant abelian sheaf. Apply
continuous cohomology to these local systems, using common refinements
to define the maps. This gives the natural comparison of Friedlander,
Proposition 5.9.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} (X : P.Base)

/-- The property of being a locally constant abelian sheaf. -/
def locallyConstantAbelian : ObjectProperty (AbelianSheaf X.obj) :=
  Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X.obj)

/-- The full subcategory of locally constant abelian sheaves. -/
abbrev LocallyConstantAbelianSheaf := (locallyConstantAbelian X).FullSubcategory

variable [(components.obj X.obj).IsConnected]

namespace Comparison

/-- A choice of vertex presentation for each locally constant sheaf. -/
def presentation (F : LocallyConstantAbelianSheaf X) : StageFrame X F.obj :=
  have : Stacks.ConstantSheaf.IsLocallyConstant (etaleTopology X.obj) F.obj := F.property
  StageFrame.ofAbelianSheaf X F.obj

variable (n : ℕ) {F G : LocallyConstantAbelianSheaf X}

/-- A map of sheaves acts by change of coefficients after passage to
a common refinement of their vertex presentations. -/
def localCoefficientMap (f : F ⟶ G) :
    (presentation X F).localGroup n ⟶ (presentation X G).localGroup n :=
  (presentation X F).changeOver (presentation X G) n
    (IsCofiltered.minToLeft _ _) (IsCofiltered.minToRight _ _) f.hom

@[reassoc]
theorem localCoefficientMap_comparison (f : F ⟶ G) :
    localCoefficientMap X n f ≫ ((presentation X G).comparison n).hom =
      ((presentation X F).comparison n).hom ≫ (cohomology X.obj n).map f.hom :=
  (presentation X F).changeOver_comparison (presentation X G) n
    (IsCofiltered.minToLeft _ _) (IsCofiltered.minToRight _ _) f.hom

end Comparison

open Comparison

/-- Continuous cohomology of the étale type with the local systems
corresponding to locally constant abelian étale sheaves. -/
def localCohomologyViaType (n : ℕ) : LocallyConstantAbelianSheaf X ⥤ Ab.{u + 1} where
  obj F := (presentation X F).localGroup n
  map f := localCoefficientMap X n f
  map_id F := by
    apply (cancel_mono ((presentation X F).comparison n).hom).mp
    rw [localCoefficientMap_comparison, Category.id_comp]
    exact (congrArg (((presentation X F).comparison n).hom ≫ ·)
      ((cohomology X.obj n).map_id F.obj)).trans (Category.comp_id _)
  map_comp {F G H} f g := by
    apply (cancel_mono ((presentation X H).comparison n).hom).mp
    rw [Category.assoc, localCoefficientMap_comparison, localCoefficientMap_comparison,
      localCoefficientMap_comparison_assoc]
    exact congrArg (((presentation X F).comparison n).hom ≫ ·)
      ((cohomology X.obj n).map_comp f.hom g.hom)

/-- Friedlander's comparison for all locally constant abelian sheaves,
natural in the coefficient sheaf in each degree. -/
def etaleTypeLocalCohomologyNatIso (n : ℕ) :
    (locallyConstantAbelian X).ι ⋙ cohomology X.obj n ≅ localCohomologyViaType X n :=
  (NatIso.ofComponents (F := localCohomologyViaType X n)
    (G := (locallyConstantAbelian X).ι ⋙ cohomology X.obj n)
    (fun F ↦ (presentation X F).comparison n)
    (fun f ↦ localCoefficientMap_comparison X n f)).symm

end EtaleHomotopy
