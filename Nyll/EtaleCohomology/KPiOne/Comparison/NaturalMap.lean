/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Comparison.Fibre
public import Nyll.EtaleCohomology.KPiOne.Comparison.EtaleCohomology

/-!
# The comparison from the fundamental group to the étale site

On finite locally constant abelian sheaves, continuous cohomology of
the stalk is a universal δ-functor. Thus the identification of invariants
with global sections extends uniquely to the canonical comparison in all
degrees. If the killing criterion holds, étale cohomology is universal
as well, so this very comparison is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf

universe u

namespace AlgebraicGeometry.EtaleKPiOne

open Stacks.GroupCohomology

attribute [local instance] isWeakSerreClass_isFiniteLocallyConstantAbelianSheaf
  isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {X : Scheme.{u}} [ConnectedSpace X] (x : GeometricPoint X)

/-- Identify the two degree-zero functors via global sections. -/
def comparisonZero :
    (groupDelta (monodromy x)).functor 0 ≅ (etaleDelta X).functor 0 :=
  ((Functor.FullyFaithful.ofFullyFaithful
    (forget₂ (ModuleCat.{u + 1} ℤ) AddCommGrpCat)).whiskeringRight (Coeff X)).preimageIso
      (groupDeltaZeroIso (monodromy x) ≪≫ invariantsIsoSections x ≪≫ (etaleDeltaZeroIso X).symm)

/-- Group cohomology on the finite local systems is universal. -/
theorem groupDelta_isUniversal : (groupDelta (monodromy x)).IsUniversal :=
  DeltaFunctor.isUniversal_of_elementwiseEffaceable _

/-- The unique morphism of δ-functors extending the comparison in degree zero. -/
def comparisonDelta : groupDelta (monodromy x) ⟶ etaleDelta X :=
  haveI := groupDelta_isUniversal x
  DeltaFunctor.IsUniversal.lift _ (comparisonZero x).hom

/-- Normalization of the comparison. -/
theorem comparisonDelta_app_zero :
    (comparisonDelta x).app 0 = (comparisonZero x).hom :=
  have := groupDelta_isUniversal x
  DeltaFunctor.IsUniversal.lift_app_zero _ _

/-- The normalization and compatibility with connecting maps characterize
the comparison. -/
theorem comparisonDelta_unique (f : groupDelta (monodromy x) ⟶ etaleDelta X)
    (h : f.app 0 = (comparisonZero x).hom) : f = comparisonDelta x :=
  have := groupDelta_isUniversal x
  DeltaFunctor.IsUniversal.hom_ext_zero _ (h.trans (comparisonDelta_app_zero x).symm)

/-- The natural comparison of Definition 4.1, equation (4.2), for an arbitrary
connected scheme and geometric point. -/
def comparison (q : ℕ) :
    fibre x ⋙ continuousGroupCohomologyFunctor.{u + 1, 0} (EtaleFundamentalGroup X x) q ⟶
      ObjectProperty.ι _ ⋙ Sheaf.functorH.{u + 1, u + 1} X.smallEtaleTopology q :=
  (groupDeltaIso (monodromy x) q).inv ≫
    Functor.whiskerRight ((comparisonDelta x).app q) (forget₂ (ModuleCat ℤ) AddCommGrpCat) ≫
    (etaleDeltaIso X q).hom

/-- The finite étale killing criterion implies that the comparison is
invertible in every degree, naturally in the coefficients. -/
theorem isIso_comparison (h : X.IsEtaleKPiOne) (q : ℕ) : IsIso (comparison x q) := by
  have := groupDelta_isUniversal x
  have := etaleDelta_effaceable h
  have := DeltaFunctor.isUniversal_of_elementwiseEffaceable (etaleDelta X)
  let e := DeltaFunctor.IsUniversal.isoOfIso (comparisonZero x)
  have : IsIso ((comparisonDelta x).app q) :=
    ⟨⟨e.inv.app q, congrArg (fun η ↦ η.app q) e.hom_inv_id,
      congrArg (fun η ↦ η.app q) e.inv_hom_id⟩⟩
  unfold comparison
  infer_instance

/-- The comparison at a given sheaf, written between the actual cohomology groups. -/
def comparisonMap (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1})
    [hF : IsFiniteLocallyConstant X.smallEtaleTopology F] (q : ℕ) :
    continuousGroupCohomology.{u + 1, 0} (EtaleFundamentalGroup X x) q ((fibre x).obj ⟨F, hF⟩) ⟶
      AddCommGrpCat.of (Sheaf.H.{u + 1} F q) :=
  (comparison x q).app ⟨F, hF⟩

end AlgebraicGeometry.EtaleKPiOne
