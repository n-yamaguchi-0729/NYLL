/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Type
public import Nyll.EtaleHomotopy.Refinement.Initial
public import Nyll.EtaleHomotopy.TopologicalType.ConstantBase

/-!
# The rigid comparison with the Artin–Mazur type

Friedlander, Proposition 4.5. Each side is defined using its own index
category. After taking homotopy types the rigid diagram is precisely the
restriction of the Artin–Mazur diagram along the initial forgetful functor.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X : Scheme.{u}} (c : P.Covers X)

namespace RigidIndex

/-- The rigid diagram after localization is obtained by restricting the
Artin–Mazur diagram. -/
theorem diagram_localization :
    diagram P X ⋙ simplicialHomotopyType = toHR c ⋙ HR.diagram X := rfl

variable [IsLocallyNoetherian X]

/-- Replace all ordinary hypercovers by the initial rigid index. -/
def artinMazurIso :
    artinMazurType X ≅ ProSSet.toProHoSSet.obj (Pro.of (diagram P X)) :=
  @Pro.reindexIso _ _ (artinMazurType X) _ _ _ (toHR c)
    (inferInstanceAs (toHR c).Initial)

end RigidIndex

/-- Friedlander, Proposition 4.5. The étale topological type of the constant
simplicial scheme recovers the Artin–Mazur étale homotopy type. -/
def etaleTypeArtinMazurIso [IsLocallyNoetherian X] :
    ProSSet.toProHoSSet.obj (etaleType (RigidIndex.base c)) ≅ artinMazurType X :=
  ProSSet.toProHoSSet.mapIso (RigidIndex.constantIso c) ≪≫ (RigidIndex.artinMazurIso c).symm

/-- Evaluation on one row of a simplicial scheme recovers the ordinary
Artin–Mazur type of that scheme. -/
def HRR.rowArtinMazurIso (X : P.Base) (s : SimplexCategoryᵒᵖ) :
    ProSSet.toProHoSSet.obj (Pro.of (rowDiagram X s)) ≅ artinMazurType (X.obj.obj s) :=
  ProSSet.toProHoSSet.mapIso (rowIso X s).symm ≪≫
    (RigidIndex.artinMazurIso (PointFamily.covers_levels X s)).symm

end EtaleHomotopy
