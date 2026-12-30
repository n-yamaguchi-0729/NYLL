/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.FrameRefinement
public import Nyll.EtaleHomotopy.ArtinMazur.RowComparison
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Pro
public import Nyll.EtaleHomotopy.TopologicalType.Functor

/-!
# The pro-local system of a trivialized sheaf

A vertex trivialization at any rigid stage determines a local system
on the étale topological type. Its class is independent of the stage
and of the trivialization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u

namespace EtaleHomotopy.EtaleFrame

variable {P : PointFamily.{u}} (X : P.Base) {C D : Type*} [Category* C] [Category* D]
  (T : D ⥤ C) [T.Full] [T.Faithful] {F G : (EtaleOpen X.obj)ᵒᵖ ⥤ C} {A B : D}
  {U V : HRR P X.obj} (e : EtaleFrame F (HRR.ordinary X U).vertexOpen (T.obj A))
  (d : EtaleFrame G (HRR.ordinary X V).vertexOpen (T.obj B))

/-- The representative constructed at the rigid stage of a trivialization. -/
abbrev vertexSystem : LocalSystem ((HRR.diagram X).obj U) D :=
  frameSystem (HRR.ordinary X U) T e

/-- The corresponding coefficient system on the étale type. -/
def frameSystemClass : (ProSSet.systems D).obj (op (etaleType X)) :=
  ProSSet.systemAt (etaleType X) U (vertexSystem X T e)

theorem vertexSystem_pullback (i : V ⟶ U) :
    vertexSystem X T (e.refineFrame ((HRR.forget X).map i)) =
      (vertexSystem X T e).pullback ((HRR.diagram X).map i) :=
  frameSystem_pullback T e ((HRR.forget X).map i)

/-- Isomorphic presheaves trivialized at two stages determine the same class. -/
theorem frameSystemClass_eq (f : F ≅ G) :
    frameSystemClass X T e = frameSystemClass X T d := by
  obtain ⟨W, i, j, _⟩ := IsCofilteredOrEmpty.cone_objs U V
  refine (ProSSet.systemAt_eq_iff (etaleType X) _ _).mpr ⟨W, i, j, ?_⟩
  change Nonempty ((vertexSystem X T e).pullback ((HRR.diagram X).map i) ≅
    (vertexSystem X T d).pullback ((HRR.diagram X).map j))
  rw [← vertexSystem_pullback, ← vertexSystem_pullback]
  exact ⟨frameSystemIso (HRR.ordinary X W) T _ _ f⟩

end EtaleHomotopy.EtaleFrame
