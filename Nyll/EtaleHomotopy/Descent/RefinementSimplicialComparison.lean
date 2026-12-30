/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.DeltaIso
public import Nyll.EtaleHomotopy.Descent.RefinementExt
public import Nyll.EtaleHomotopy.Descent.RefinementSimplicialDelta

/-!
# Hypercover comparison for a simplicial scheme

The filtered colimit of the cohomology of the diagonal section complexes
is naturally isomorphic to étale cohomology. Universality extends the
canonical identification with global sections to every degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable (X : SimplicialObject Scheme.{u})

/-- Friedlander's Theorem 3.8 for simplicial schemes, as an isomorphism
of cohomological δ-functors on abelian étale sheaves. -/
def simplicialHypercoverDeltaIso :
    simplicialHypercoverDelta X ≅ Resolution.sheafDelta (etaleTopology X) :=
  DeltaFunctor.IsUniversal.isoOfIso (F := simplicialHypercoverDelta X)
    (G := Resolution.sheafDelta (etaleTopology X))
    (SimplicialHR.cohomologyAlongZeroIso (𝟭 (SimplicialHR X)))

/-- In every degree the cohomology of the diagonal complexes, after
refinement, computes the étale cohomology of the simplicial scheme. -/
def simplicialHypercoverCohomologyIso (n : ℕ) :
    simplicialHypercoverCohomology X n ≅ cohomology X n :=
  Resolution.deltaIsoApp (simplicialHypercoverDeltaIso X) n

/-- The comparison in degree zero is the descent of sections. -/
theorem simplicialHypercoverCohomologyIso_zero :
    simplicialHypercoverCohomologyIso X 0 =
      SimplicialHR.cohomologyAlongZeroIso (𝟭 (SimplicialHR X)) :=
  Iso.ext (DeltaFunctor.IsUniversal.isoOfIso_hom_app_zero (F := simplicialHypercoverDelta X)
    (G := Resolution.sheafDelta (etaleTopology X))
    (SimplicialHR.cohomologyAlongZeroIso (𝟭 (SimplicialHR X))))

variable {X}

/-- Compatibility with the connecting maps in sheaf cohomology. -/
@[reassoc]
theorem simplicialHypercoverCohomologyIso_δ {S : ShortComplex (AbelianSheaf X)}
    (hS : S.ShortExact) (n : ℕ) :
    (simplicialHypercoverCohomologyIso X n).hom.app S.X₃ ≫
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) =
      (simplicialHypercoverDelta X).δ hS n ≫
        (simplicialHypercoverCohomologyIso X (n + 1)).hom.app S.X₁ :=
  (simplicialHypercoverDeltaIso X).hom.comm hS n

end EtaleHomotopy
