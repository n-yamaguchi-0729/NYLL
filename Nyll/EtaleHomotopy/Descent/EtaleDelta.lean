/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementExt
public import Nyll.EtaleHomotopy.Site.EtalePullback
public import Nyll.EtaleHomotopy.Site.TransportDelta

/-!
# Pullback in étale cohomology as a morphism of δ-functors

For any map of simplicial schemes, exact inverse image transports
the extension class of a short exact sequence. Associativity then
gives compatibility with the connecting morphisms in the coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y : SimplicialObject Scheme.{u}} (f : Y ⟶ X)

/-- The connecting homomorphisms in the coefficient sheaf commute with pullback. -/
@[reassoc]
theorem cohomologyPullback_δ {S : ShortComplex (AbelianSheaf X)} (hS : S.ShortExact) (n : ℕ) :
    (cohomologyPullback f n).app S.X₃ ≫
        AddCommGrpCat.ofHom (Sheaf.H.δ (hS.map_of_exact (inverseImage f)) n (n + 1) rfl) =
      AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) ≫
        (cohomologyPullback f (n + 1)).app S.X₁ :=
  ConcreteCategory.hom_ext _ _ (ExactTower.Comparison.transport_δ (pullbackIntegers f).hom hS n)

/-- Étale cohomology of the inverse image as a δ-functor in the coefficients on the base. -/
def pullbackDelta : DeltaFunctor (AbelianSheaf X) Ab.{u + 1} :=
  ModuleSheafCohomology.extDeltaFunctor (inverseImage f) ((integerResolution Y).obj 0)

/-- The canonical morphism of δ-functors induced by a map of simplicial schemes. -/
def cohomologyPullbackDelta : Resolution.sheafDelta (etaleTopology X) ⟶ pullbackDelta f :=
  ExactTower.Comparison.transportDelta (pullbackIntegers f).hom

end EtaleHomotopy
