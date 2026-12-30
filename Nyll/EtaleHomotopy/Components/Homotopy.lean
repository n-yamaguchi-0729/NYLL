/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Basic
public import Nyll.EtaleHomotopy.Hypercover.Homotopy
public import Nyll.EtaleHomotopy.Pro.Homotopy.Family

/-!
# Homotopies on connected components

A vertical homotopy of hypercover maps induces a simplicial homotopy on
the simplicial sets of connected components of the diagonals.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- The homotopy of maps on connected components associated to an augmented homotopy. -/
def EtaleDiagram.Homotopy.components {X Y : Scheme.{u}} {U : EtaleDiagram X allDegrees}
    {V : EtaleDiagram Y allDegrees} {f : X ⟶ Y} {φ ψ : U.Hom V f}
    (H : EtaleDiagram.Homotopy φ ψ) :
    SSet.Homotopy (components.map φ.simplicial) (components.map ψ.simplicial) :=
  simplicialHomotopyOfFamily (f := φ.simplicial) (g := ψ.simplicial)
    schemeComponents H.app H.naturality H.zero H.one

/-- The homotopy on components of diagonals induced by a vertical homotopy. -/
def SimplicialHypercover.Homotopy.components {X Y : SimplicialObject Scheme.{u}}
    {U : SimplicialHypercover X} {V : SimplicialHypercover Y} {f : X ⟶ Y}
    {φ ψ : U.Hom V f} (H : SimplicialHypercover.Homotopy φ ψ) :
    SSet.Homotopy (components.map φ.diagonal) (components.map ψ.diagonal) :=
  simplicialHomotopyOfFamily (f := φ.diagonal) (g := ψ.diagonal)
    schemeComponents (fun n => (H.app (op ⦋n⦌)).app n)
    (fun {m n} b a => by
      change ((U.map b.op).app n trivial ≫ (U.row (op ⦋m⦌)).map b trivial trivial) ≫
        (H.app (op ⦋m⦌)).app m (b ≫ a) = (H.app (op ⦋n⦌)).app n a ≫
          (V.map b.op).app n trivial ≫ (V.row (op ⦋m⦌)).map b trivial trivial
      rw [Category.assoc, (H.app (op ⦋m⦌)).naturality, H.naturality_assoc])
    (fun n => (H.app (op ⦋n⦌)).zero n) (fun n => (H.app (op ⦋n⦌)).one n)

end EtaleHomotopy
