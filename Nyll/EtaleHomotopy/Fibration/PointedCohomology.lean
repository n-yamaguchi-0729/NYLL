/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedInitial
public import Nyll.EtaleHomotopy.Fibration.RigidLift
public import Nyll.EtaleHomotopy.Descent.RefinementRigidComparison

/-!
# Cohomology along the pointed comparison

Friedlander, Corollary 6.3. The forgetful functor from pointed
homotopy classes is initial. Thus the comparison of section complexes
from rigid to pointed hypercovers is an isomorphism, naturally in the
abelian étale sheaf. The construction records the image of each stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {i : P.ι}

namespace PointedHR

variable {X : SimplicialObject Scheme.{u}} (x : P.spec i ⟶ X _⦋0⦌)

/-- Initiality identifies the colimit of section cohomology over pointed
hypercovers with the colimit over ordinary hypercovers. -/
def cohomologyMapIso (n : ℕ) :
    SimplicialHR.cohomologyAlong (forget x) n ≅ simplicialHypercoverCohomology X n := by
  letI := initial_forget (P := P) (i := i) x
  refine NatIso.ofComponents (fun F ↦ Functor.Final.colimitIso (forget x).op
    (SimplicialHR.sectionCohomology F.obj n)) ?_
  intro F G f
  exact (colimit.pre_map
    ((SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}).cohomologyMap n f.hom)
    (forget x).op).symm

/-- A class on a pointed cover goes to the same class on the unpointed cover. -/
@[reassoc]
theorem ι_cohomologyMapIso (n : ℕ) (F : AbelianSheaf X) (U : PointedHR x) :
    SimplicialHR.cohomologyι (forget x) F n U ≫ (cohomologyMapIso x n).hom.app F =
      SimplicialHR.cohomologyι (𝟭 _) F n ((forget x).obj U) :=
  colimit.ι_pre (SimplicialHR.sectionCohomology F.obj n) (forget x).op (op U)

/-- Pointed hypercovers compute the étale cohomology of the simplicial scheme. -/
def cohomologyIso (n : ℕ) :
    SimplicialHR.cohomologyAlong (forget x) n ≅ cohomology X n :=
  cohomologyMapIso x n ≪≫ simplicialHypercoverCohomologyIso X n

end PointedHR

namespace PointedBase

variable (X : PointedBase P i)

/-- The rigid and pointed hypercover colimits of section cohomology agree. -/
def cohomologyComparison (n : ℕ) :
    HRR.hypercoverCohomology X.right n ≅
      SimplicialHR.cohomologyAlong (PointedHR.forget X.basePoint) n :=
  HRR.cohomologyMapIso X.right n ≪≫ (PointedHR.cohomologyMapIso X.basePoint n).symm

/-- A class on a rigid stage goes to its class on the associated pointed stage. -/
@[reassoc]
theorem ι_cohomologyComparison (n : ℕ) (F : AbelianSheaf X.right.obj) (U : HRR P X.right.obj) :
    SimplicialHR.cohomologyι (HRR.toSimplicialHR X.right) F n U ≫
      (X.cohomologyComparison n).hom.app F =
        SimplicialHR.cohomologyι (PointedHR.forget X.basePoint) F n (X.toPointedHR.obj U) := by
  let e := (PointedHR.cohomologyMapIso X.basePoint n).app F
  apply (cancel_mono e.hom).mp
  rw [Category.assoc]
  change _ ≫ ((_ ≫ e.inv) ≫ e.hom) = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (HRR.ι_cohomologyMapIso X.right n F U).trans
    (PointedHR.ι_cohomologyMapIso X.basePoint n F (X.toPointedHR.obj U)).symm

/-- The isomorphism is induced by the actual forgetful map on the indexing categories. -/
theorem cohomologyComparison_hom (n : ℕ) (F : AbelianSheaf X.right.obj) :
    (X.cohomologyComparison n).hom.app F =
      colimit.pre ((PointedHR.forget X.basePoint).op ⋙ SimplicialHR.sectionCohomology F.obj n)
        X.toPointedHR.op := by
  apply colimit.hom_ext (F := (HRR.toSimplicialHR X.right).op ⋙
    SimplicialHR.sectionCohomology F.obj n)
  intro U
  exact (X.ι_cohomologyComparison n F U.unop).trans (colimit.ι_pre
    ((PointedHR.forget X.basePoint).op ⋙ SimplicialHR.sectionCohomology F.obj n)
    X.toPointedHR.op U).symm

end PointedBase

end EtaleHomotopy
