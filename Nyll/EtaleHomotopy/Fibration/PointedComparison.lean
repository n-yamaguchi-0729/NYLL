/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedType
public import Nyll.EtaleHomotopy.Fibration.RigidLift
public import Nyll.EtaleHomotopy.Pro.Completion.Forget

/-!
# The pointed comparison map

The pointed ordinary and rigid pro-homotopy types are related by
restriction to rigid hypercovers. Forgetting the marked vertex of the
ordinary type recovers the usual unpointed type by initiality.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {i : P.ι}

namespace PointedHR

variable {X : SimplicialObject Scheme.{u}}

/-- Unpointed homotopy types of the diagrams agree level by level. -/
def diagramForgetIso {T : Scheme.{u}} (x : T ⟶ X _⦋0⦌) (t : T) :
    diagram x t ⋙ forgetHoPointedSSet ≅ forget x ⋙ SimplicialHR.diagram X :=
  NatIso.ofComponents (fun U ↦ forgetHoPointedSSetIso.app (U.as.stage t)) (by
    intro U V f
    obtain ⟨φ, rfl⟩ := exists_map f
    exact forgetHoPointedSSetIso.hom.naturality (PointedHypercover.stageMap t φ))

/-- Pointed hypercovers compute the ordinary unpointed pro-homotopy type. -/
def forgetProType (x : P.spec i ⟶ X _⦋0⦌) (t : P.spec i) :
    SimplicialHR.proType X ≅ (Pro.map forgetHoPointedSSet).obj (proType x t) :=
  @Pro.reindexIso _ _ (SimplicialHR.proType X) (PointedHR x) _ _ (forget x)
    (initial_forget (P := P) (i := i) x) ≪≫ (Pro.ofIso (diagramForgetIso x t)).symm

end PointedHR

namespace PointedBase

variable (X : PointedBase P i)

/-- The natural comparison induced by forgetting the other rigid markings. -/
def comparison :
    PointedHR.proType X.basePoint (P.pt i) ⟶ toProHoPointedSSet.obj X.etaleType :=
  (PointedHR.proType X.basePoint (P.pt i)).reindexHom X.toPointedHR

/-- Forgetting the base point of the rigid type commutes with localization. -/
def forgetEtaleTypeIso :
    (Pro.map forgetHoPointedSSet).obj (toProHoPointedSSet.obj X.etaleType) ≅
      ProSSet.toProHoSSet.obj (EtaleHomotopy.etaleType X.right) :=
  (Pro.mapNatIso forgetHoPointedSSetIso).app X.etaleType

/-- The pointed comparison recovers the ordinary comparison on forgetting the point. -/
theorem comparison_forget :
    (PointedHR.forgetProType X.basePoint (P.pt i)).hom ≫
      (Pro.map forgetHoPointedSSet).map X.comparison ≫ X.forgetEtaleTypeIso.hom =
        HRR.fromSimplicialType X.right := by
  apply Pro.Hom.ext
  intro U
  let e := forgetHoPointedSSetIso.app (X.stage U)
  change (SimplicialHR.proType X.right.obj).stage
    ((HRR.toSimplicialHR X.right).obj U)
    ((𝟙 _ ≫ e.inv) ≫ forgetHoPointedSSet.map (𝟙 _) ≫ e.hom) =
      (SimplicialHR.proType X.right.obj).stage ((HRR.toSimplicialHR X.right).obj U) (𝟙 _)
  erw [forgetHoPointedSSet.map_id, Category.id_comp, Category.id_comp, Iso.inv_hom_id]
  rfl

end PointedBase

end EtaleHomotopy
