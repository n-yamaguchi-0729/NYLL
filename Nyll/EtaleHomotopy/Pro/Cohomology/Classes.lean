/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Continuous
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered

/-!
# Classes in continuous simplicial cohomology

Every class comes from a stage. Equality and vanishing can be tested by
pullback to a common refinement. The statements use ordinary, unlifted
cohomology classes at the individual stages.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

variable (M : AddCommGrpCat.{u}) (n : ℕ)

variable (X : Pro.{w, t} SSet.{u})

/-- A continuous cohomology class has a representative on a single stage. -/
theorem exists_cohomology_stage (x : (continuousCohomology M n).obj (op X)) :
    ∃ (i : X.I) (a : (simplicialCohomology M n).obj (op (X.diagram.obj i))),
      cohomologyι M n X i (ULift.up a) = x := by
  have : PreservesFilteredColimitsOfSize.{t, w} (forget AddCommGrpCat.{max w t u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t u, max w t u} _
  obtain ⟨j, a, h⟩ := Concrete.colimit_exists_rep
    (X.diagram.op ⋙ simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t}) x
  exact ⟨j.unop, a.down, h⟩

/-- Two stage classes represent the same class if and only if they
become equal under pullback to a common refinement. -/
theorem cohomologyι_eq_iff {i j : X.I}
    (x : (simplicialCohomology M n).obj (op (X.diagram.obj i)))
    (y : (simplicialCohomology M n).obj (op (X.diagram.obj j))) :
    cohomologyι M n X i (ULift.up x) = cohomologyι M n X j (ULift.up y) ↔
      ∃ (k : X.I) (a : k ⟶ i) (b : k ⟶ j),
        (simplicialCohomology M n).map (X.diagram.map a).op x =
          (simplicialCohomology M n).map (X.diagram.map b).op y := by
  have : PreservesFilteredColimitsOfSize.{t, w} (forget AddCommGrpCat.{max w t u}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t u, max w t u} _
  refine (Concrete.colimit_rep_eq_iff_exists
    (X.diagram.op ⋙ simplicialCohomology M n ⋙ AddCommGrpCat.uliftFunctor.{max w t})
    (i := op i) (j := op j) (ULift.up x) (ULift.up y)).trans ?_
  constructor
  · rintro ⟨k, a, b, h⟩
    exact ⟨k.unop, a.unop, b.unop, congrArg ULift.down h⟩
  · rintro ⟨k, a, b, h⟩
    exact ⟨op k, a.op, b.op, congrArg ULift.up h⟩

/-- A stage class vanishes in continuous cohomology exactly when it
vanishes after refinement. -/
theorem cohomologyι_eq_zero_iff {i : X.I}
    (x : (simplicialCohomology M n).obj (op (X.diagram.obj i))) :
    cohomologyι M n X i (ULift.up x) = 0 ↔
      ∃ (k : X.I) (a : k ⟶ i), (simplicialCohomology M n).map (X.diagram.map a).op x = 0 := by
  rw [← map_zero (cohomologyι M n X i).hom]
  refine (cohomologyι_eq_iff M n X (j := i) x 0).trans ?_
  simp only [map_zero]
  exact ⟨fun ⟨k, a, _, h⟩ ↦ ⟨k, a, h⟩, fun ⟨k, a, h⟩ ↦ ⟨k, a, a, h⟩⟩

end EtaleHomotopy.ProSSet
