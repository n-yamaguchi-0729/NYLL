/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.RowComparison

/-!
# Rowwise colimits for ordinary and rigid hypercovers

For an arbitrary contravariant invariant of one row, the comparison
on colimits is the map induced by the forgetful functor itself. This
is the rowwise input to the spectral sequence argument in Friedlander,
Corollary 4.6.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} (X : P.Base) (s : SimplexCategoryᵒᵖ)
  {C : Type*} [Category* C] (F : (HR (X.obj.obj s))ᵒᵖ ⥤ C) [HasColimit F]

instance hasColimit_rigidRow :
    HasColimit ((toSimplicialHR X).op ⋙ (SimplicialHR.evaluate X.obj s).op ⋙ F) :=
  inferInstanceAs (HasColimit ((toSimplicialHR X ⋙ SimplicialHR.evaluate X.obj s).op ⋙ F))

/-- The comparison map for the row invariants is an isomorphism. -/
instance isIso_colimit_pre_row :
    IsIso (colimit.pre ((SimplicialHR.evaluate X.obj s).op ⋙ F) (toSimplicialHR X).op) := by
  have : ((toSimplicialHR X).op ⋙ (SimplicialHR.evaluate X.obj s).op).Final :=
    inferInstanceAs (toSimplicialHR X ⋙ SimplicialHR.evaluate X.obj s).op.Final
  exact IsIso.of_isIso_fac_right
    (colimit.pre_pre F (SimplicialHR.evaluate X.obj s).op (toSimplicialHR X).op)

/-- Comparison, in the direction from rigid to ordinary hypercovers. -/
def rowColimitIso :
    colimit ((toSimplicialHR X).op ⋙ (SimplicialHR.evaluate X.obj s).op ⋙ F) ≅
      colimit ((SimplicialHR.evaluate X.obj s).op ⋙ F) :=
  asIso (colimit.pre _ (toSimplicialHR X).op)

@[reassoc (attr := simp)]
theorem ι_rowColimitIso_hom (U : HRR P X.obj) :
    colimit.ι ((toSimplicialHR X).op ⋙ (SimplicialHR.evaluate X.obj s).op ⋙ F) (op U) ≫
      (rowColimitIso X s F).hom =
      colimit.ι ((SimplicialHR.evaluate X.obj s).op ⋙ F) (op ((toSimplicialHR X).obj U)) :=
  colimit.ι_pre _ _ _

end HRR

end EtaleHomotopy
