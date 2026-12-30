/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedGroups
public import Nyll.EtaleHomotopy.Fibration.PointedType
public import Nyll.EtaleHomotopy.Pro.Completion.SharpFundamentalGroup
public import Nyll.EtaleHomotopy.Pro.Levelwise
public import Nyll.EtaleHomotopy.Pro.Reindex

/-!
# Fundamental groups of pointed hypercover diagrams

The simplicial fundamental groups used in the classification of
pointed principal fibrations identify canonically with the fundamental
groups in the pointed homotopy category. This identification commutes
with the restriction maps between pro-objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u w v

namespace EtaleHomotopy.PointedHR

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}
  [LocallyNoetherianLevels X] [PreconnectedSpace T] [(components.obj X).IsPreconnected]
  (t : T)

variable (x) in
/-- The identification is natural on the pointed homotopy classes of refinements. -/
def diagramGroupIso : diagram x t ⋙ homotopyπ₁ ≅ groups x t :=
  NatIso.ofComponents (fun U ↦ homotopyπ₁Iso.app (U.as.stage t)) (by
    intro U V f
    obtain ⟨φ, rfl⟩ := exists_map f
    exact homotopyπ₁Iso.hom.naturality (PointedHypercover.stageMap t φ))

/-- Identification of the two fundamental pro-groups for any indexing family. -/
def proGroupIso {I : Type w} [Category.{v} I] [IsCofiltered I] (D : I ⥤ PointedHR x) :
    homotopyProπ₁.obj (Pro.of (D ⋙ diagram x t)) ≅ groupSystem t D :=
  Pro.ofIso (Functor.isoWhiskerLeft D (diagramGroupIso x t))

/-- A restriction of the diagram induces the corresponding restriction of
fundamental pro-groups. -/
theorem proGroupIso_reindex {I : Type (u + 1)} [Category.{u + 1} I] [IsCofiltered I]
    (D : I ⥤ PointedHR x) :
    homotopyProπ₁.map ((proType x t).reindexHom D) ≫ (proGroupIso t D).hom =
      (proGroupIso t (𝟭 (PointedHR x))).hom ≫ (groupSystem t (𝟭 (PointedHR x))).reindexHom D := by
  apply Pro.Hom.ext
  intro i
  let e := (diagramGroupIso x t).app (D.obj i)
  let P := homotopyProπ₁.obj (proType x t)
  change P.stage (D.obj i) (homotopyπ₁.map (𝟙 _) ≫ e.hom) =
    P.stage (D.obj i) (e.hom ≫ 𝟙 _)
  erw [homotopyπ₁.map_id, Category.id_comp]

end EtaleHomotopy.PointedHR
