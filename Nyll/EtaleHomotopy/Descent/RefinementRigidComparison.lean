/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementRigidDelta
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialComparison

/-!
# Rigid hypercovers compute étale cohomology

Composing the canonical reindexing isomorphism with the hypercover
comparison gives Friedlander's Corollary 4.6 for abelian sheaves.
A class on a rigid hypercover has exactly the image obtained by
forgetting the marked points and applying the ordinary comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.HRR

variable {P : PointFamily.{u}} (X : P.Base)

/-- The forward comparison between the two diagrams is the canonical
map on colimits induced by forgetting the marked points. -/
theorem cohomologyMapIso_hom_app (n : ℕ) (F : AbelianSheaf X.obj) :
    (cohomologyMapIso X n).hom.app F =
      colimit.pre (SimplicialHR.sectionCohomology F.obj n) (toSimplicialHR X).op := rfl

/-- Friedlander's Corollary 4.6 as an isomorphism of cohomological δ-functors. -/
def hypercoverDeltaIso : hypercoverDelta X ≅ Resolution.sheafDelta (etaleTopology X.obj) :=
  deltaIso X ≪≫ simplicialHypercoverDeltaIso X.obj

/-- The degreewise isomorphism, natural in the abelian étale sheaf. -/
def hypercoverCohomologyIso (n : ℕ) : hypercoverCohomology X n ≅ cohomology X.obj n :=
  cohomologyMapIso X n ≪≫ simplicialHypercoverCohomologyIso X.obj n

/-- In degree zero the rigid comparison descends global sections. -/
theorem hypercoverCohomologyIso_zero :
    hypercoverCohomologyIso X 0 = SimplicialHR.cohomologyAlongZeroIso (toSimplicialHR X) := by
  unfold hypercoverCohomologyIso
  rw [simplicialHypercoverCohomologyIso_zero]
  apply Iso.ext
  apply NatTrans.ext
  funext F
  exact SimplicialHR.pre_colimitZeroIso_assoc (toSimplicialHR X) F
    ((cohomologyZeroIsoGamma X.obj).inv.app F)

/-- Evaluation of the rigid comparison on the class of a chosen rigid hypercover. -/
@[reassoc]
theorem ι_hypercoverCohomologyIso (n : ℕ) (F : AbelianSheaf X.obj) (U : HRR P X.obj) :
    SimplicialHR.cohomologyι (toSimplicialHR X) F n U ≫
      (hypercoverCohomologyIso X n).hom.app F =
        SimplicialHR.cohomologyι (𝟭 _) F n ((toSimplicialHR X).obj U) ≫
          (simplicialHypercoverCohomologyIso X.obj n).hom.app F :=
  ι_cohomologyMapIso_assoc X n F U ((simplicialHypercoverCohomologyIso X.obj n).hom.app F)

/-- The isomorphism carries rigid connecting morphisms to the usual
connecting morphisms of étale cohomology. -/
@[reassoc]
theorem hypercoverCohomologyIso_δ {S : ShortComplex (AbelianSheaf X.obj)}
    (hS : S.ShortExact) (n : ℕ) :
    (hypercoverCohomologyIso X n).hom.app S.X₃ ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) =
      (hypercoverDelta X).δ hS n ≫ (hypercoverCohomologyIso X (n + 1)).hom.app S.X₁ :=
  (hypercoverDeltaIso X).hom.comm hS n

end EtaleHomotopy.HRR
