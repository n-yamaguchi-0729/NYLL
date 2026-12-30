/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.DeltaIso
public import Nyll.EtaleHomotopy.Descent.RefinementRigidLift
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialDelta

/-!
# Comparing rigid and ordinary diagonal refinement diagrams

Rigid refinements lift cochains in each diagonal degree. The canonical
map on colimits is therefore a morphism between universal δ-functors.
It preserves the degree-zero global section, so is an isomorphism in
every degree. This uses no initiality assumption on the functor out
of the rigid index category.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.HRR

variable {P : PointFamily.{u}} (X : P.Base)

/-- The lifting property within the rigid indexing diagram. -/
theorem hasLifts_of_epi {F G : AbelianSheaf X.obj} (η : F ⟶ G) [Epi η] :
    (SimplicialHypercover.presheafRefinementComplex X.obj Ab.{u + 1}).HasLiftsAlong
      (toSimplicialHR X) η.hom := by
  intro n U x
  obtain ⟨V, i, y, hy⟩ := exists_rigid_section_lift X U η (op ⦋n⦌) n x
  exact ⟨V, i, (forget X).map i, y, rfl, hy⟩

/-- The colimit of the cohomology of sections on the rigid diagram. -/
abbrev hypercoverCohomology (n : ℕ) : AbelianSheaf X.obj ⥤ Ab.{u + 1} :=
  SimplicialHR.cohomologyAlong (toSimplicialHR X) n

/-- After passage to rigid refinements, the presheaf cokernel of
a sheaf epimorphism has zero cohomology in every degree. -/
theorem hypercoverPresheafDelta_vanishes :
    RefinementDescent.Vanishes (sheafToPresheaf (etaleTopology X.obj) Ab.{u + 1})
      ((SimplicialHypercover.presheafRefinementComplex X.obj Ab.{u + 1}).reindexedDelta
        (toSimplicialHR X)) :=
  fun _ _ η _ n ↦ (hasLifts_of_epi X η).isZero_cokernel n

/-- The cohomological δ-functor computed on the rigid diagram. -/
def hypercoverDelta : DeltaFunctor (AbelianSheaf X.obj) Ab.{u + 1} :=
  (hypercoverPresheafDelta_vanishes X).restrict

theorem hypercoverDelta_functor (n : ℕ) :
    (hypercoverDelta X).functor n = hypercoverCohomology X n := rfl

instance : (hypercoverDelta X).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective _ fun n I _ ↦
    SimplicialHR.cohomologyAlong_isZero (toSimplicialHR X) I n

/-- Forgetting marked points gives a morphism of cohomological δ-functors. -/
def deltaMap : hypercoverDelta X ⟶ simplicialHypercoverDelta X.obj :=
  (hypercoverPresheafDelta_vanishes X).restrictMap
    (simplicialHypercoverPresheafDelta_vanishes X.obj)
    ((SimplicialHypercover.presheafRefinementComplex X.obj Ab.{u + 1}).reindexMap
      (toSimplicialHR X))

theorem deltaMap_app (n : ℕ) (F : AbelianSheaf X.obj) :
    ((deltaMap X).app n).app F =
      colimit.pre (SimplicialHR.sectionCohomology F.obj n) (toSimplicialHR X).op := rfl

/-- The canonical map of colimits is an isomorphism of δ-functors. -/
def deltaIso : hypercoverDelta X ≅ simplicialHypercoverDelta X.obj := by
  have : IsIso ((deltaMap X).app 0) := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro F
    exact SimplicialHR.isIso_pre_zero (toSimplicialHR X) F
  exact Resolution.deltaIsoOfMap (deltaMap X)

/-- The degreewise comparison of the two diagrams of diagonal cohomology. -/
def cohomologyMapIso (n : ℕ) :
    hypercoverCohomology X n ≅ simplicialHypercoverCohomology X.obj n :=
  Resolution.deltaIsoApp (deltaIso X) n

/-- A class represented on a rigid hypercover maps to the same class
on its underlying simplicial hypercover. -/
@[reassoc]
theorem ι_cohomologyMapIso (n : ℕ) (F : AbelianSheaf X.obj) (U : HRR P X.obj) :
    SimplicialHR.cohomologyι (toSimplicialHR X) F n U ≫
      (cohomologyMapIso X n).hom.app F =
        SimplicialHR.cohomologyι (𝟭 _) F n ((toSimplicialHR X).obj U) :=
  colimit.ι_pre (SimplicialHR.sectionCohomology F.obj n) (toSimplicialHR X).op (op U)

end EtaleHomotopy.HRR
