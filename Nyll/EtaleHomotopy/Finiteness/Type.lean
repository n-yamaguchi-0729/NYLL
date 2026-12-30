/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.PointedInitial
public import Nyll.EtaleHomotopy.Fibration.PointedComparison

/-!
# The pro-homotopy type of noetherian hypercovers

In the notation of Friedlander, Corollary 7.2, the pointed pro-object
`nht` is obtained from the diagram for `ht` by restriction to noetherian
hypercovers. Its stages are represented by pointed simplicial sets finite
in every degree. Forgetting the point recovers the unpointed comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {P : PointFamily.{u}} {i : P.ι}

namespace SimplicialNHR

/-- Unpointed homotopy types on the noetherian full subcategory. -/
def diagram (X : SimplicialObject Scheme.{u}) : SimplicialNHR X ⥤ HoSSet.{u} :=
  (noetherianHypercover X).ι ⋙ SimplicialHR.diagram X

/-- Unpointed pro-homotopy type computed on noetherian hypercovers. -/
def proType (hb : NoetherianLevels X) : Pro.{u + 1, u + 1} HoSSet.{u} :=
  letI := isCofiltered hb
  Pro.of (diagram X)

/-- Restriction of the full pro-homotopy type to noetherian stages. -/
def comparison (hb : NoetherianLevels X) : SimplicialHR.proType X ⟶ proType hb :=
  letI := isCofiltered hb
  (SimplicialHR.proType X).reindexHom (noetherianHypercover X).ι

end SimplicialNHR

namespace PointedNHR

variable (hb : NoetherianLevels X)

/-- The pointed diagram on noetherian hypercovers. -/
def diagram (x : T ⟶ X _⦋0⦌) (t : T) : PointedNHR x ⥤ HoPointedSSet.{u} :=
  (noetherianPointedHypercover x).ι ⋙ PointedHR.diagram x t

/-- The pointed pro-homotopy type `nht` of Corollary 7.2. -/
def proType (x : T ⟶ X _⦋0⦌) (t : T) : Pro.{u + 1, u + 1} HoPointedSSet.{u} :=
  letI := isCofiltered hb x
  Pro.of (diagram x t)

/-- The arrow from the pointed type indexed by all hypercovers to `nht`. -/
def comparison (x : T ⟶ X _⦋0⦌) (t : T) : PointedHR.proType x t ⟶ proType hb x t :=
  letI := isCofiltered hb x
  (PointedHR.proType x t).reindexHom (noetherianPointedHypercover x).ι

/-- Explicit representative of a stage of `nht`. -/
theorem diagram_obj {x : T ⟶ X _⦋0⦌} (t : T) (U : PointedNHR x) :
    (diagram x t).obj U = pointedHomotopyType.obj (U.obj.as.stage t) := rfl

/-- Every representative supplied by the diagram has finitely many
simplices in every dimension. -/
theorem finite_stage {x : T ⟶ X _⦋0⦌} (t : T) (U : PointedNHR x)
    (n : SimplexCategoryᵒᵖ) : Finite ((U.obj.as.stage t).right.obj n) :=
  SimplicialHypercover.Noetherian.finite_diagonal U.property n

variable (x : P.spec i ⟶ X _⦋0⦌) (t : P.spec i)

/-- Forgetting a geometric point on the noetherian type. -/
def forgetProType :
    SimplicialNHR.proType hb ≅ (Pro.map forgetHoPointedSSet).obj (proType hb x t) := by
  have := isCofiltered hb x
  exact @Pro.reindexIso _ _ (SimplicialNHR.proType hb) (PointedNHR x) _ _ (forget x)
    (initial_forget hb x) ≪≫
    (Pro.ofIso (Functor.isoWhiskerLeft (noetherianPointedHypercover x).ι
      (PointedHR.diagramForgetIso x t))).symm

/-- Compatibility of the restriction map with forgetting a geometric lift. -/
theorem comparison_forget :
    (PointedHR.forgetProType x t).hom ≫ (Pro.map forgetHoPointedSSet).map (comparison hb x t) =
      SimplicialNHR.comparison hb ≫ (forgetProType hb x t).hom := by
  apply Pro.Hom.ext
  intro U
  let e := forgetHoPointedSSetIso.app (U.obj.as.stage t)
  change (SimplicialHR.proType X).stage (SimplicialHR.obj U.obj.as.cover)
    ((𝟙 _ ≫ e.inv) ≫ forgetHoPointedSSet.map (𝟙 _)) =
      (SimplicialHR.proType X).stage (SimplicialHR.obj U.obj.as.cover)
        (𝟙 _ ≫ 𝟙 _ ≫ e.inv)
  erw [forgetHoPointedSSet.map_id, Category.comp_id, Category.id_comp, Category.id_comp]

end PointedNHR

end EtaleHomotopy
