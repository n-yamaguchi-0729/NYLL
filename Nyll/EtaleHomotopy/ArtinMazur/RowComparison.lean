/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Rows
public import Nyll.EtaleHomotopy.ArtinMazur.Comparison
public import Nyll.EtaleHomotopy.Hypercover.SimplicialType

/-!
# Comparison on all rows at once

In Friedlander, Corollary 4.6, it is enough to have initiality after
evaluation at each row. The rows are compared simplicially. The comparison
on the diagonal itself is only asserted to be a morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} (X : P.Base)

/-- Forget the rigid markings without passing to homotopy classes. -/
def forget : HRR P X.obj ⥤ SimplicialHypercover X.obj where
  obj := ordinary X
  map i := ⟨(overId i).toHypercover (PointFamily.covers_levels X) (PointFamily.covers_levels X)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the marked points and pass to homotopy classes of maps. -/
def toSimplicialHR : HRR P X.obj ⥤ SimplicialHR X.obj :=
  forget X ⋙ SimplicialHR.quotient X.obj

/-- Restricting the forgetful functor at one row is an initial functor. -/
instance (s : SimplexCategoryᵒᵖ) :
    (toSimplicialHR X ⋙ SimplicialHR.evaluate X.obj s).Initial :=
  RigidIndex.initial_evaluate X.obj s (PointFamily.covers_levels X s)

/-- Comparison on diagonal homotopy types given by the forgetful functor. -/
def fromSimplicialType :
    SimplicialHR.proType X.obj ⟶ ProSSet.toProHoSSet.obj (etaleType X) :=
  (SimplicialHR.proType X.obj).reindexHom (toSimplicialHR X)

/-- Taking all ordinary hypercovers recovers the rowwise Artin–Mazur diagram. -/
def ordinaryRowsIso :
    X.obj ⋙ artinMazur ≅ SimplicialHR.proRows (𝟭 (SimplicialHR X.obj)) :=
  SimplicialHR.proRowsIso _ fun s => inferInstanceAs (SimplicialHR.evaluate X.obj s).Initial

/-- The same identification for rigid hypercovers. -/
def rigidRowsIso : X.obj ⋙ artinMazur ≅ SimplicialHR.proRows (toSimplicialHR X) :=
  SimplicialHR.proRowsIso _ fun _ => inferInstance

/-- The two row diagrams agree as simplicial objects of the pro-homotopy category. -/
def rowComparison :
    SimplicialHR.proRows (𝟭 (SimplicialHR X.obj)) ≅ SimplicialHR.proRows (toSimplicialHR X) :=
  (ordinaryRowsIso X).symm ≪≫ rigidRowsIso X

/-- This is precisely the map given by reindexing along the forgetful functor.
The proof uses only the two rowwise initiality results. -/
theorem rowComparison_hom_app (s : SimplexCategoryᵒᵖ) :
    (rowComparison X).hom.app s =
      ((SimplicialHR.proRows (𝟭 (SimplicialHR X.obj))).obj s).reindexHom
        (toSimplicialHR X) := by
  apply (cancel_epi ((ordinaryRowsIso X).hom.app s)).mp
  have h : (ordinaryRowsIso X).hom.app s ≫ (rowComparison X).hom.app s =
      (rigidRowsIso X).hom.app s :=
    Iso.hom_inv_id_assoc ((ordinaryRowsIso X).app s) _
  rw [h]
  apply Pro.Hom.ext
  intro U
  exact ((artinMazurType (X.obj.obj s)).post_id _).symm

end HRR

end EtaleHomotopy
