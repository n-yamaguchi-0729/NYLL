/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Finiteness.LocalComparison
public import Nyll.EtaleHomotopy.Comparison.PointedLocalEquivalence

/-!
# The local coefficient comparison for Corollary 7.2

Every small abelian local system on a pointed noetherian stage of a
connected base admits a geometric model at that stage. Thus the actual
comparison on continuous cohomology is invertible in every degree,
without an initiality assumption on the noetherian subcategory.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedNHR

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  [(components.obj X).IsConnected] {P : PointFamily.{u}} {i : P.ι}
  {x : P.spec i ⟶ X _⦋0⦌} (U : PointedNHR x)
  (L : LocalSystem (components.obj U.obj.as.cover.diagonal) Ab.{u}) (n : ℕ)

/-- Continuous cohomology with a system on a noetherian stage, computed
over all noetherian refinements of that stage. -/
def localCohomology : Ab.{u + 1} :=
  colimit (localDiagram U (AbelianSystemModel.nonempty U.obj.as.cover L).some n)

/-- The map induced by inclusion of the noetherian pointed refinements. -/
def localCoefficientComparison :
    localCohomology U L n ⟶ PointedHR.localCohomology U.obj.as L n :=
  localComparison U (AbelianSystemModel.nonempty U.obj.as.cover L).some n

/-- Restriction to pointed noetherian hypercovers computes the same
cohomology for every system of local coefficients at every stage. -/
theorem isIso_localCoefficientComparison (hb : NoetherianLevels X) :
    IsIso (localCoefficientComparison U L n) :=
  isIso_localComparison U (AbelianSystemModel.nonempty U.obj.as.cover L).some n hb

/-- A representative over a noetherian refinement is sent to the same
representative over its image in the full pointed homotopy category. -/
@[reassoc]
theorem ι_localCoefficientComparison (V : Over U) :
    colimit.ι (localDiagram U (AbelianSystemModel.nonempty U.obj.as.cover L).some n) (op V) ≫
      localCoefficientComparison U L n =
    colimit.ι (PointedHR.localDiagram (U := U.obj.as)
      (AbelianSystemModel.nonempty U.obj.as.cover L).some n)
      (op ((Over.post (X := U) (noetherianPointedHypercover x).ι).obj V)) :=
  ι_localComparison U (AbelianSystemModel.nonempty U.obj.as.cover L).some n V

end EtaleHomotopy.PointedNHR
