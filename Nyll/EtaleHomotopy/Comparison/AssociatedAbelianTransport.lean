/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedAbelian
public import Nyll.EtaleHomotopy.Comparison.AssociatedTransport

/-!
# Abelian systems from principal fibrations

A realization of the vertex cocycle of an abelian system yields an
abelian sheaf with this system. Its edge automorphisms are precisely
the given additive automorphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration

open Comparison EtaleFrame EtaleHomotopy.PrincipalFibration.Associated

variable {X : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels X]
  {U : SimplicialHypercover X} {A : Ab.{u}}
  (P : PrincipalFibration (Aut A) X) (e : P.descent.Frame U.augmentation)

/-- The tautological abelian system of a principal fibration with a frame. -/
abbrev associatedAbelianSystem : LocalSystem (components.obj U.diagonal) Ab.{u} :=
  frameSystem U liftAb (P.associatedAbelianFrame (MonoidHom.id _) e)

theorem associatedAbelianSystem_along {x y : (components.obj U.diagonal) _⦋0⦌}
    (a : (components.obj U.diagonal).Edge x y) :
    ((P.associatedAbelianSystem e).along a).hom = (e.cocycle.c a.edge).asIso.hom := by
  apply along_of_eval liftAb (P.associatedAbelianFrame (MonoidHom.id _) e)
  apply (forget Ab).map_injective
  exact P.eval_cocycle ((forget Ab).mapAut A) e a.edge

/-- The abelian realization of a local coefficient system over the given stage. -/
def associatedAbelianSystemIso (L : LocalSystem (components.obj U.diagonal) Ab.{u})
    (b : ∀ x : (components.obj U.diagonal) _⦋0⦌, L.fiber x ≅ A)
    (h : e.cocycle = L.vertexCocycle b) : L ≅ P.associatedAbelianSystem e :=
  LocalSystem.isoOfAlong b (by
    intro x y a
    erw [associatedAbelianSystem_along, h]
    exact (L.vertexCocycle_along b a).symm)

end EtaleHomotopy.PrincipalFibration
