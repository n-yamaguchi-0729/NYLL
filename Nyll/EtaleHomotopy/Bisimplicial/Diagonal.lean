/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Acyclic
public import Nyll.EtaleHomotopy.Bisimplicial.Final
public import Nyll.EtaleHomotopy.Descent.SheafDeltaIso
public import Nyll.EtaleHomotopy.Site.ReindexCohomology

/-!
# Étale cohomology of the diagonal

Friedlander, Proposition 2.5. The exact restriction to the diagonal
induces an isomorphism of δ-functors on abelian sheaves on a
bisimplicial scheme. Finality gives degree zero. The explicit
contraction of the operator complexes yields universality.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.Bisimplicial

variable (X : Index ⥤ Scheme.{u})

attribute [local instance high] abelianSheafHasExt

/-- The canonical map of δ-functors induced by diagonal restriction. -/
def diagonalMap :
    Resolution.sheafDelta (etaleTopology X) ⟶ reindexDelta X (Functor.diag _) :=
  Resolution.sheafDeltaMap (reindexSheaf X (Functor.diag _) Ab.{u + 1})
    (reindexCohomology X (Functor.diag _))
    (fun hS n ↦ reindexCohomology_δ X (Functor.diag _) hS n)

/-- Restriction to the diagonal computes the cohomology of a bisimplicial scheme. -/
def diagonalDeltaIso :
    Resolution.sheafDelta (etaleTopology X) ≅ reindexDelta X (Functor.diag _) := by
  have h : (reindexDelta X (Functor.diag _)).IsUniversal :=
    DeltaFunctor.isUniversal_of_isZero_injective _ (fun n I _ ↦ diagonal_acyclic X I n)
  have := diagonal_final
  have := isIso_reindexCohomology_zero X (Functor.diag _)
  exact Resolution.sheafDeltaIso (hE := h) (reindexSheaf X (Functor.diag _) Ab.{u + 1})
    (reindexCohomology X (Functor.diag _))
    (fun hS n ↦ reindexCohomology_δ X (Functor.diag _) hS n)

/-- Friedlander 2.5 in degree `n`, natural in the sheaf. -/
def diagonalCohomologyIso (n : ℕ) :
    cohomology X n ≅ reindexSheaf X (Functor.diag _) Ab.{u + 1} ⋙
      cohomology (Functor.diag _ ⋙ X) n :=
  Resolution.sheafDeltaIsoApp (reindexSheaf X (Functor.diag _) Ab.{u + 1})
    (diagonalDeltaIso X) n (reindexCohomology X (Functor.diag _) n) (fun _ ↦ rfl)

/-- The forward map is the actual restriction on cohomology. -/
theorem diagonalCohomologyIso_hom (n : ℕ) :
    (diagonalCohomologyIso X n).hom = reindexCohomology X (Functor.diag _) n := rfl

end EtaleHomotopy.Bisimplicial
