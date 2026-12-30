/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Cech.Simplicial
public import Nyll.EtaleHomotopy.Hypercover.Index
public import Nyll.EtaleHomotopy.Tensor.Scheme

/-!
# Noetherian simplicial schemes and hypercovers

Noetherianity is imposed in each degree of the base and each
bidegree of the hypercover. In particular, the simplicial set
of connected components of its diagonal is finite in each degree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- Noetherianity in every simplicial degree. -/
def NoetherianLevels (X : SimplicialObject Scheme.{u}) : Prop :=
  ∀ n, AlgebraicGeometry.IsNoetherian (X.obj n)

/-- A noetherian hypercover in the sense of Friedlander, Chapter 7. -/
def SimplicialHypercover.Noetherian {X : SimplicialObject Scheme.{u}}
    (U : SimplicialHypercover X) : Prop :=
  ∀ s n, AlgebraicGeometry.IsNoetherian ((U.row s).obj n trivial)

variable {X : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}

theorem NoetherianLevels.locallyNoetherian (h : NoetherianLevels X) :
    LocallyNoetherianLevels X :=
  ⟨fun n => (h n).toIsLocallyNoetherian⟩

theorem NoetherianLevels.finite_components (h : NoetherianLevels X) (n : SimplexCategoryᵒᵖ) :
    Finite ((components.obj X).obj n) := by
  have := h n
  have := locallyConnectedSpace_of_isLocallyNoetherian (X.obj n)
  exact inferInstanceAs (Finite (ConnectedComponents (X.obj n)))

theorem SimplicialHypercover.Noetherian.vertices (h : U.Noetherian) :
    NoetherianLevels U.vertices := fun s => h s 0

theorem SimplicialHypercover.Noetherian.diagonal (h : U.Noetherian) :
    NoetherianLevels U.diagonal := fun s => h s s.unop.len

/-- The diagonal of a noetherian hypercover has finitely many components in every degree. -/
theorem SimplicialHypercover.Noetherian.finite_diagonal (h : U.Noetherian)
    (n : SimplexCategoryᵒᵖ) : Finite ((components.obj U.diagonal).obj n) :=
  h.diagonal.finite_components n

theorem Copies.isNoetherian (S : Scheme.{u}) [AlgebraicGeometry.IsNoetherian S]
    (B : Type u) [Finite B] : AlgebraicGeometry.IsNoetherian (Copies S B) := by
  have : CompactSpace (Copies S B) := (sigmaMk (fun _ : B => S)).compactSpace
  exact ⟨⟩

theorem NoetherianLevels.tensor (h : NoetherianLevels X) (K : SSet.{u})
    [∀ n, Finite (K.obj n)] : NoetherianLevels (tensorScheme X K) := by
  intro n
  have := h n
  exact Copies.isNoetherian (X.obj n) (K.obj n)

end EtaleHomotopy
