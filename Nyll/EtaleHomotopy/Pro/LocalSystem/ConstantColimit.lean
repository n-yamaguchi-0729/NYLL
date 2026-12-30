/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Refinement
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Comparison
public import Nyll.EtaleHomotopy.Pro.Cohomology.Continuous

/-!
# Continuous cohomology of constant local systems

The slice comparison and cofinality of the forgetful functor show
that the local coefficient construction specializes to continuous
simplicial cohomology with constant coefficients.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

variable (X : Pro.{w, t} SSet.{u}) (i : X.I) (M : AddCommGrpCat.{u}) (n : ℕ)

/-- Constant local systems on any two stages determine the same system
on the pro-object. -/
theorem systemAt_constant (j : X.I) :
    systemAt X i (LocalSystem.constant _ M) = systemAt X j (LocalSystem.constant _ M) := by
  obtain ⟨k, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  exact (systemAt_eq_iff X _ _).mpr ⟨k, a, b, ⟨Iso.refl _⟩⟩

/-- For constant coefficients, the diagram on the slice agrees with
the restriction of the ordinary cohomology diagram. -/
noncomputable def localCohomologyDiagramConstantIso :
    (localCohomologyDiagram X i n).obj (LocalSystem.constant _ M) ≅
      (Over.forget i).op ⋙ X.diagram.op ⋙
        simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t} :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (Over.post X.diagram).op
    (LocalSystem.overConstantCohomologyIso M n (X.diagram.obj i)))
      AddCommGrpCat.uliftFunctor.{max w t}

/-- The continuous local cohomology of a constant system is canonically
isomorphic to the continuous cohomology with the given constant group. -/
noncomputable def localCohomologyConstantIso :
    (localCohomology X i n).obj (LocalSystem.constant _ M) ≅
      (continuousCohomology M n).obj (op X) :=
  colim.mapIso (localCohomologyDiagramConstantIso X i M n) ≪≫
    Functor.Final.colimitIso (Over.forget i).op
      (X.diagram.op ⋙ simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t})

end EtaleHomotopy.ProSSet
