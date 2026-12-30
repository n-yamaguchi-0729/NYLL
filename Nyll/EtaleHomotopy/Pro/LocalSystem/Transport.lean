/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Basic

/-!
# Transport of local coefficients

For a simplicial operator the transition isomorphism carries values
at the restricted simplex to values at the original simplex. Allowing
an explicit proof of equality with the restriction avoids transporting
objects across equalities of simplices.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable {l m n : SimplexCategory} (L : LocalSystem X A)

/-- The coefficient object over a simplex. -/
def fiber (x : X.obj (op n)) : A :=
  L.obj.obj (op (X.elementsMk _ x))

/-- The morphism of the category of simplices induced by a simplicial
operator and a specified equality of simplices. -/
def simplexMap (a : m ⟶ n) {x : X.obj (op m)} {y : X.obj (op n)}
    (h : X.map a.op y = x) : op (X.elementsMk _ x) ⟶ op (X.elementsMk _ y) :=
  (CategoryTheory.Functor.Elements.homMk a.op h).op

/-- Transition of coefficients from a restricted simplex to the original one. -/
def transport (a : m ⟶ n) {x : X.obj (op m)} {y : X.obj (op n)}
    (h : X.map a.op y = x) : L.fiber x ⟶ L.fiber y :=
  L.obj.map (simplexMap a h)

instance (a : m ⟶ n) {x : X.obj (op m)} {y : X.obj (op n)}
    (h : X.map a.op y = x) : IsIso (L.transport a h) :=
  L.property (simplexMap a h)

/-- Transport for the identity operator is the identity on the fiber. -/
theorem transport_id (x : X.obj (op n)) (h : X.map (𝟙 n).op x = x) :
    L.transport (𝟙 n) h = 𝟙 (L.fiber x) :=
  L.obj.map_id _

/-- Successive transports agree with transport for the composite. -/
theorem transport_comp (a : l ⟶ m) (b : m ⟶ n)
    {x : X.obj (op l)} {y : X.obj (op m)} {z : X.obj (op n)}
    (h : X.map a.op y = x) (k : X.map b.op z = y) (e : X.map (a ≫ b).op z = x) :
    L.transport (a ≫ b) e = L.transport a h ≫ L.transport b k :=
  L.obj.map_comp (simplexMap a h) (simplexMap b k)

/-- A map of local systems commutes with transport. -/
theorem transport_naturality {L M : LocalSystem X A} (φ : L ⟶ M)
    (a : m ⟶ n) {x : X.obj (op m)} {y : X.obj (op n)} (h : X.map a.op y = x) :
    L.transport a h ≫ φ.hom.app (op (X.elementsMk _ y)) =
      φ.hom.app (op (X.elementsMk _ x)) ≫ M.transport a h :=
  φ.hom.naturality (simplexMap a h)

end EtaleHomotopy.LocalSystem
