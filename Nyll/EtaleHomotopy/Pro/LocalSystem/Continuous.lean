/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cohomology
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pro
public import Nyll.EtaleHomotopy.Pro.Slice
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Continuous cohomology with local coefficients

For a system given on stage `i` we take cohomology at all stages
lying over `i`, with the pulled-back coefficients, and take the
filtered colimit. The construction is functorial in the local system.
See Friedlander, *Étale Homotopy of Simplicial Schemes*, Definition 5.1.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

variable (X : Pro.{w, t} SSet.{u}) (i : X.I) (n : ℕ)

/-- Cohomology at the stages above `i`, with pullback maps attached to
commuting triangles of refinements. -/
noncomputable def localCohomologyDiagram :
    LocalSystem (X.diagram.obj i) AddCommGrpCat.{u} ⥤
      (Over i)ᵒᵖ ⥤ AddCommGrpCat.{max w t u} :=
  LocalSystem.overCohomology _ _ n ⋙
    (Functor.whiskeringLeft _ _ _).obj (Over.post X.diagram).op ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max w t}

/-- Continuous cohomology with local coefficients represented at a
specified stage. -/
noncomputable def localCohomology :
    LocalSystem (X.diagram.obj i) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{max w t u} :=
  localCohomologyDiagram X i n ⋙ colim

variable (L : LocalSystem (X.diagram.obj i) AddCommGrpCat.{u})

/-- The local cohomology diagram has the ordinary cohomology with
pulled-back coefficients at each stage. -/
theorem localCohomologyDiagram_obj_obj {j : X.I} (a : j ⟶ i) :
    ((localCohomologyDiagram X i n).obj L).obj (op (Over.mk a)) =
      AddCommGrpCat.uliftFunctor.{max w t}.obj
        ((L.pullback (X.diagram.map a)).cohomology n) := rfl

/-- The map from cohomology on a single refinement into the continuous
cohomology group with local coefficients. -/
noncomputable def localCohomologyι {j : X.I} (a : j ⟶ i) :
    AddCommGrpCat.uliftFunctor.{max w t}.obj
      ((L.pullback (X.diagram.map a)).cohomology n) ⟶ (localCohomology X i n).obj L :=
  colimit.ι ((localCohomologyDiagram X i n).obj L) (op (Over.mk a))

/-- Maps out of cohomology with local coefficients are determined on
the stages refining the stage of definition of the coefficients. -/
theorem localCohomology_ext {V : AddCommGrpCat.{max w t u}}
    {f g : (localCohomology X i n).obj L ⟶ V}
    (h : ∀ (j : X.I) (a : j ⟶ i), localCohomologyι X i n L a ≫ f =
      localCohomologyι X i n L a ≫ g) : f = g :=
  colimit.hom_ext (F := (localCohomologyDiagram X i n).obj L)
    (fun j ↦ h j.unop.left j.unop.hom)

end EtaleHomotopy.ProSSet
