/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Continuous

/-!
# Independence of the stage of a local coefficient system

Replacing a coefficient system by its pullback to a refinement leaves
its continuous cohomology unchanged. In particular the isomorphism
class of the result depends only on the system on the pro-object.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet

variable (X : Pro.{w, t} SSet.{u}) {i j : X.I} (n : ℕ)

variable (L : LocalSystem (X.diagram.obj i) AddCommGrpCat.{u})

/-- The diagram with the restricted coefficients agrees with the
restriction of the cohomology diagram to the smaller slice. -/
noncomputable def localCohomologyDiagramRestrictionIso (a : j ⟶ i) :
    (localCohomologyDiagram X j n).obj (L.pullback (X.diagram.map a)) ≅
      (Over.map a).op ⋙ (localCohomologyDiagram X i n).obj L := by
  change ((Over.post X.diagram).op ⋙ (LocalSystem.overCohomology _ _ n).obj
    (L.pullback (X.diagram.map a))) ⋙ AddCommGrpCat.uliftFunctor.{max w t} ≅ _
  rw [LocalSystem.overCohomology_pullback]
  exact Functor.isoWhiskerRight (NatIso.op (Pro.overMapPostIso X.diagram a))
    ((LocalSystem.overCohomology _ _ n).obj L ⋙ AddCommGrpCat.uliftFunctor.{max w t})

/-- Cohomology with local coefficients is unchanged on replacing a
representative by its pullback to a finer stage. -/
noncomputable def localCohomologyRestrictionIso (a : j ⟶ i) :
    (localCohomology X j n).obj (L.pullback (X.diagram.map a)) ≅
      (localCohomology X i n).obj L := by
  have := Pro.initial_overMap a
  exact colim.mapIso (localCohomologyDiagramRestrictionIso X n L a) ≪≫
    Functor.Final.colimitIso (Over.map a).op ((localCohomologyDiagram X i n).obj L)

/-- Representatives of the same pro-local system have isomorphic
continuous cohomology groups. Choosing a comparison of the representatives
on a common refinement gives the isomorphism. -/
theorem nonempty_localCohomology_iso_of_systemAt_eq
    (M : LocalSystem (X.diagram.obj j) AddCommGrpCat.{u})
    (h : systemAt X i L = systemAt X j M) :
    Nonempty ((localCohomology X i n).obj L ≅ (localCohomology X j n).obj M) := by
  obtain ⟨k, a, b, ⟨e⟩⟩ := (systemAt_eq_iff X L M).mp h
  exact ⟨(localCohomologyRestrictionIso X n L a).symm ≪≫
    (localCohomology X k n).mapIso e ≪≫ localCohomologyRestrictionIso X n M b⟩

end EtaleHomotopy.ProSSet
