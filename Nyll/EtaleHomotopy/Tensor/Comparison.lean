/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Adjunction
public import Nyll.EtaleHomotopy.Tensor.Diagonal
public import Nyll.EtaleHomotopy.TopologicalType.Functor
public import Nyll.EtaleHomotopy.Pro.Adjunction

/-!
# The finite tensor formula for the étale topological type

Friedlander, Proposition 4.7. The forward map is given by tensoring
rigid hypercovers. The right adjoint on indices supplies a strict inverse.
We work with any finite simplicial set, including all standard simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u w t

namespace EtaleHomotopy

open MonoidalCategory

namespace Pro

variable {C : Type*} [Category* C] {X Y : Pro.{w, t} C}
  {a : Y.I ⥤ X.I} {b : X.I ⥤ Y.I}

/-- The inverse of a levelwise isomorphism after a left adjoint reindexing
has strict representatives, obtained from the inverse and the counit. -/
def strictInverse (adj : a ⊣ b) (e : a ⋙ X.diagram ≅ Y.diagram) : Strict Y X :=
  (Strict.mk (X := Y) (Y := X.reindex a) (𝟭 _) e.inv).comp (X.reindexStrictInv adj)

theorem strictIso_inv [a.Initial] (adj : a ⊣ b) (e : a ⋙ X.diagram ≅ Y.diagram) :
    (strictIso a e : X ≅ Y).inv = (strictInverse adj e).toHom :=
  congrArg (fun f : X.reindex a ⟶ X => (ofIso e).inv ≫ f) (X.reindexInv_eq_strict adj)

/-- Isomorphism with both strict representatives as its defining maps. -/
def adjointIso (adj : a ⊣ b) (e : a ⋙ X.diagram ≅ Y.diagram) : X ≅ Y where
  hom := strict a e.hom
  inv := (strictInverse adj e).toHom
  hom_inv_id := by
    have : a.Initial := Functor.initial_of_adjunction adj
    rw [← strictIso_hom, ← strictIso_inv adj, Iso.hom_inv_id]
  inv_hom_id := by
    have : a.Initial := Functor.initial_of_adjunction adj
    rw [← strictIso_hom, ← strictIso_inv adj, Iso.inv_hom_id]

end Pro

namespace ProSSet

/-- Product of a pro-simplicial set with a constant simplicial set,
formed stage by stage. -/
def times (K : SSet.{u}) : ProSSet.{u} ⥤ ProSSet.{u} := Pro.map (tensorRight K)

end ProSSet

variable {P : PointFamily.{u}} (X : P.Base) (K : SSet.{u})

/-- The strict comparison from the étale type of a tensor to the tensor of
the étale type. This direction makes sense without any finiteness assumption. -/
def etaleTensorComparison :
    Pro.Strict (etaleType (tensorBase X K)) ((ProSSet.times K).obj (etaleType X)) where
  index := HRR.tensorIndex P X.obj K
  map := (HRR.tensorDiagramIso X K).hom

variable [K.Finite]

/-- The strict inverse, using the universal refinements over nondegenerate pairs. -/
def etaleTensorInverse :
    Pro.Strict ((ProSSet.times K).obj (etaleType X)) (etaleType (tensorBase X K)) :=
  Pro.strictInverse (HRR.tensorAdjunction P X.obj K) (HRR.tensorDiagramIso X K)

/-- Friedlander, Proposition 4.7, for any finite simplicial set. -/
def etaleTensorIso :
    etaleType (tensorBase X K) ≅ (ProSSet.times K).obj (etaleType X) :=
  Pro.adjointIso (HRR.tensorAdjunction P X.obj K) (HRR.tensorDiagramIso X K)

theorem etaleTensorIso_hom : (etaleTensorIso X K).hom = (etaleTensorComparison X K).toHom := rfl

theorem etaleTensorIso_inv : (etaleTensorIso X K).inv = (etaleTensorInverse X K).toHom := rfl

/-- In particular the tensor formula holds for simplices of any dimension. -/
def etaleSimplexIso (n : ℕ) :
    etaleType (tensorBase X Δ[n]) ≅ (ProSSet.times Δ[n]).obj (etaleType X) :=
  etaleTensorIso X Δ[n]

end EtaleHomotopy
