/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.DeltaIso
public import Nyll.EtaleHomotopy.Descent.RefinementSheaf
public import Nyll.EtaleHomotopy.Descent.RefinementExt

/-!
# Hypercover comparison for an ordinary scheme

The degree-zero identification with global sections extends uniquely
to an isomorphism of universal δ-functors. The target uses Ext from
the constant integer sheaf, so its boundary maps are the usual
connecting morphisms of sheaf cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian

variable (X : Scheme.{u})

/-- Friedlander's Theorem 3.8 for an ordinary scheme, as an isomorphism
of δ-functors natural in the abelian étale sheaf. -/
def hypercoverDeltaIso : hypercoverDelta X ≅ Resolution.sheafDelta X.smallEtaleTopology :=
  DeltaFunctor.IsUniversal.isoOfIso (F := hypercoverDelta X)
    (G := Resolution.sheafDelta X.smallEtaleTopology) (hypercoverCohomologyZeroIso X)

/-- The comparison in every degree, with the original section complexes
on the source and Ext from the constant integer sheaf on the target. -/
def hypercoverCohomologyIso (n : ℕ) : hypercoverCohomology X n ≅ levelCohomology X n :=
  Resolution.deltaIsoApp (hypercoverDeltaIso X) n

/-- In degree zero this is descent of sections on a hypercover. -/
theorem hypercoverCohomologyIso_zero :
    hypercoverCohomologyIso X 0 = hypercoverCohomologyZeroIso X :=
  Iso.ext (DeltaFunctor.IsUniversal.isoOfIso_hom_app_zero (F := hypercoverDelta X)
    (G := Resolution.sheafDelta X.smallEtaleTopology) (hypercoverCohomologyZeroIso X))

variable {X}

/-- The comparison commutes with the connecting morphisms of the
long exact sequences of sheaf cohomology. -/
@[reassoc]
theorem hypercoverCohomologyIso_δ {S : ShortComplex (LevelSheaf X)}
    (hS : S.ShortExact) (n : ℕ) :
    (hypercoverCohomologyIso X n).hom.app S.X₃ ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) =
      (hypercoverDelta X).δ hS n ≫ (hypercoverCohomologyIso X (n + 1)).hom.app S.X₁ :=
  (hypercoverDeltaIso X).hom.comm hS n

end EtaleHomotopy
