/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Ordinary
public import Nyll.EtaleHomotopy.Hypercover.Cofiltered
public import Mathlib.CategoryTheory.Filtered.Final
public import Nyll.EtaleHomotopy.Refinement.Evaluation

/-!
# Initiality of the forgetful functor to homotopy classes

The two geometric refinements give exactly the two conditions for initiality
in Friedlander, Proposition 4.5. Neither a canonical choice of refinement
nor a unique map to a nonrigid hypercover is needed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidIndex

variable {P : PointFamily.{u}} {X : Scheme.{u}} (c : P.Covers X)

/-- Forget the marked points, keeping the actual maps. -/
def forget : RigidIndex P X ⥤ Hypercover X where
  obj := ordinary c
  map i := ⟨(overId i).toHom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the marked points and pass to homotopy classes. -/
def toHR : RigidIndex P X ⥤ HR X := forget c ⋙ HR.quotient X

theorem toHR_map {U V : RigidIndex P X} (i : U ⟶ V) :
    (toHR c).map i = HR.map (U := ordinary c U) (V := ordinary c V) (overId i).toHom := rfl

variable [IsLocallyNoetherian X]

/-- The ordinary rigid index is initial in the homotopy category of hypercovers. -/
instance : (toHR c).Initial := by
  refine Functor.initial_of_exists_of_isCofiltered _ ?_ ?_
  · rintro ⟨V⟩
    obtain ⟨U, ⟨φ⟩⟩ := V.exists_rigid_refinement P (𝟙 X)
    exact ⟨U, ⟨HR.map (U := ordinary c U) (V := V) φ⟩⟩
  · rintro ⟨V⟩ U φ ψ
    obtain ⟨f, rfl⟩ := HR.map_surjective (ordinary c U) V φ
    obtain ⟨g, rfl⟩ := HR.map_surjective (ordinary c U) V ψ
    obtain ⟨W, i, ⟨H⟩⟩ := exists_homotopy_refinement c f g
    refine ⟨W, i, ?_⟩
    erw [toHR_map, ← HR.map_comp, ← HR.map_comp]
    exact HR.map_eq_of_homotopy (U := ordinary c W) (V := V) (H.changeBase (Category.id_comp _))

/-- Evaluating the full rigid index at one row and forgetting the markings
still gives an initial functor. -/
theorem initial_evaluate (Y : SimplicialObject Scheme.{u}) [LocallyNoetherianLevels Y]
    (s : SimplexCategoryᵒᵖ) (c : P.Covers (Y.obj s)) :
    (HRR.evaluate P Y s ⋙ toHR c).Initial := by
  have := LocallyNoetherianLevels.level (X := Y) s
  infer_instance

end RigidIndex

end EtaleHomotopy
