/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Contraction
public import Nyll.EtaleHomotopy.Site.Cohomology
public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Nyll.EtaleHomotopy.Site.SimplexSystem

/-!
# The horizontal resolution on a bisimplicial scheme

At a bidegree the system of chains depends only on the first index.
It is exact by evaluation on simplices. Passing to the associated
sheaves gives the resolution for Friedlander, Proposition 2.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

open SimplexResolution

/-- Index the simplex chains by the horizontal coordinate. -/
abbrev horizontal :
    ((SimplexCategoryᵒᵖ)ᵒᵖ ⥤ Ab.{u + 1}) ⥤ Indexᵒᵖ ⥤ Ab.{u + 1} :=
  (Functor.whiskeringLeft _ _ _).obj (CategoryTheory.Prod.fst _ _).op

variable (X : Index ⥤ Scheme.{u}) (R : Ab.{u + 1})

/-- The system representing horizontal degree `p`, before taking the associated sheaf. -/
abbrev rowSystem (p : ℕ) := horizontal.obj (system R (p + 1))

/-- The resolution obtained by varying the first simplicial index. -/
def rowResolution : ExactTower (AbelianSheaf X) :=
  ((systemTower R).map horizontal).map (sheafOfSystem X Ab.{u + 1})

/-- The augmentation target is the constant sheaf. -/
theorem rowResolution_zero :
    (rowResolution X R).obj 0 = (constantSheaf (etaleTopology X) _).obj R := rfl

/-- The term in horizontal degree `p` is the sheaf associated to the row system. -/
theorem rowResolution_succ (p : ℕ) :
    (rowResolution X R).obj (p + 1) = (sheafOfSystem X _).obj (rowSystem R p) := rfl

end EtaleHomotopy.Bisimplicial
