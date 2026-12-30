/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.Lift
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialComparison
public import Nyll.EtaleHomotopy.Descent.RefinementReindex

/-!
# Diagonal cohomology on noetherian hypercovers

For a cofiltered diagram of hypercovers the canonical map into the
full colimit is an isomorphism whenever the diagram lifts cochains
along epimorphisms. The resulting comparison with étale cohomology
applies to noetherian hypercovers without initiality of their inclusion.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}}

namespace SimplicialHR

variable {J : Type (u + 1)} [SmallCategory J] [IsCofiltered J] (a : J ⥤ SimplicialHR X)

/-- Lifting of cochains along all sheaf epimorphisms within a fixed diagram. -/
def LiftsCochains : Prop :=
  ∀ {F G : AbelianSheaf X} (η : F ⟶ G) [Epi η],
    (SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}).HasLiftsAlong a η.hom

variable {a}

/-- Universal δ-functor comparison on a cofiltered diagram with cochain lifting. -/
def LiftsCochains.cohomologyMapIso (h : LiftsCochains a) (n : ℕ) :
    cohomologyAlong a n ≅ simplicialHypercoverCohomology X n := by
  let K := SimplicialHypercover.presheafRefinementComplex X Ab.{u + 1}
  have hv : RefinementDescent.Vanishes (sheafToPresheaf (etaleTopology X) Ab.{u + 1})
      (K.reindexedDelta a) :=
    fun _ _ η _ k => (h η).isZero_cokernel k
  have : hv.restrict.IsUniversal :=
    DeltaFunctor.isUniversal_of_isZero_injective _ fun k I _ => cohomologyAlong_isZero a I k
  let θ : hv.restrict ⟶ simplicialHypercoverDelta X :=
    hv.restrictMap (simplicialHypercoverPresheafDelta_vanishes X) (K.reindexMap a)
  have : IsIso (θ.app 0) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro F
    exact isIso_pre_zero a F
  exact Resolution.deltaIsoApp (Resolution.deltaIsoOfMap θ) n

theorem LiftsCochains.cohomologyMapIso_hom (h : LiftsCochains a) (n : ℕ)
    (F : AbelianSheaf X) :
    (h.cohomologyMapIso n).hom.app F = colimit.pre (sectionCohomology F.obj n) a.op := rfl

end SimplicialHR

namespace SimplicialNHR

variable (hb : NoetherianLevels X)

/-- The canonical colimit comparison on noetherian hypercovers. -/
def cohomologyMapIso (n : ℕ) :
    SimplicialHR.cohomologyAlong (noetherianHypercover X).ι n ≅
      simplicialHypercoverCohomology X n :=
  letI := isCofiltered hb
  SimplicialHR.LiftsCochains.cohomologyMapIso (a := (noetherianHypercover X).ι)
    (fun η _ => hasLifts_of_epi hb η) n

theorem cohomologyMapIso_hom (n : ℕ) (F : AbelianSheaf X) :
    (cohomologyMapIso hb n).hom.app F =
      colimit.pre (SimplicialHR.sectionCohomology F.obj n) (noetherianHypercover X).ι.op := rfl

/-- A noetherian representative maps to its own class in the full colimit. -/
@[reassoc]
theorem ι_cohomologyMapIso (n : ℕ) (F : AbelianSheaf X) (U : SimplicialNHR X) :
    SimplicialHR.cohomologyι (noetherianHypercover X).ι F n U ≫
      (cohomologyMapIso hb n).hom.app F = SimplicialHR.cohomologyι (𝟭 _) F n U.obj :=
  colimit.ι_pre (SimplicialHR.sectionCohomology F.obj n) (noetherianHypercover X).ι.op (op U)

/-- Noetherian hypercovers compute étale cohomology of every abelian sheaf. -/
def cohomologyIso (n : ℕ) :
    SimplicialHR.cohomologyAlong (noetherianHypercover X).ι n ≅ cohomology X n :=
  cohomologyMapIso hb n ≪≫ simplicialHypercoverCohomologyIso X n

end SimplicialNHR

end EtaleHomotopy
