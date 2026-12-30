/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedModelIso
public import Nyll.EtaleHomotopy.Comparison.RealizedSystem

/-!
# A criterion for a pointed hypercover comparison

From the fundamental pro-group and the comparison on the local systems
coming from geometric data, deduce the full condition of Theorem 6.2(c)
for the reindexing of the connected homotopy type.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open Comparison LocalSystem LocalSystem.Homotopy

variable {X : SimplicialObject Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}
  [LocallyNoetherianLevels X] [(components.obj X).IsConnected]
  {x : P.spec i ⟶ X _⦋0⦌} {J : Type (u + 1)} [Category.{u + 1} J] [IsCofiltered J]
  (H : J ⥤ PointedHR x)

/-- The restriction of the connected diagram induces the original comparison. -/
theorem map_connectedReindex (t : P.spec i) :
    (Pro.map connectedInclusion).map ((connectedProType x t).reindexHom H) =
      (proType x t).reindexHom H := by
  apply Pro.Hom.ext
  intro j
  change (proType x t).stage (H.obj j)
    (connectedInclusion.map (𝟙 ((connectedDiagram x t).obj (H.obj j)))) =
    (proType x t).stage (H.obj j) (𝟙 _)
  rw [connectedInclusion.map_id]
  rfl

/-- The comparison theorem with geometric coefficients suffices for all models. -/
theorem cohomologicalEquivalence_reindex
    (hπ : IsIso (homotopyProπ₁.map ((proType x (P.pt i)).reindexHom H)))
    (h : ∀ (j : J) {L : LocalSystem (components.obj (H.obj j).as.cover.diagonal) Ab.{u}}
      (D : AbelianSystemModel (H.obj j).as.cover L) (q : ℕ),
      IsIso (colimit.pre (localDiagram (U := (H.obj j).as) D q) (Over.post (X := j) H).op)) :
    ProHoPointedSSet.CohomologicalEquivalence ((connectedProType x (P.pt i)).reindexHom H) := by
  refine ProHoPointedSSet.cohomologicalEquivalence_reindex (connectedProType x (P.pt i)) H ?_ ?_
  · rw [map_connectedReindex]
    exact hπ
  intro j M q a
  obtain ⟨b, rfl⟩ := Model.exists_data (X := (H.obj j).as.stage (P.pt i))
    (H.obj j).as.preconnected a
  let D := (AbelianSystemModel.nonempty (H.obj j).as.cover b.system).some
  exact isIso_pre_markedDiagram H j b D (h j D q)

end EtaleHomotopy.PointedHR
