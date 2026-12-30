/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Refinement.Evaluation
public import Nyll.EtaleHomotopy.Refinement.Ordinary
public import Nyll.EtaleHomotopy.TopologicalType.Functor
public import Nyll.EtaleHomotopy.Pro.Levelwise

/-!
# Constant bases and the topological type of one scheme

The diagonal of a constant horizontal diagram is naturally isomorphic to
its vertical row. This yields a strict comparison before passing to the
homotopy category of simplicial sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace RigidIndex

variable {P : PointFamily.{u}} {X : Scheme.{u}}

/-- The simplicial schemes in the ordinary rigid index. -/
def schemes (P : PointFamily.{u}) (X : Scheme.{u}) :
    RigidIndex P X ⥤ SimplicialObject Scheme.{u} where
  obj U := U.val.simplicial
  map i := (overId i).toHom.simplicial
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The rigid diagram of simplicial sets for an ordinary scheme. -/
def diagram (P : PointFamily.{u}) (X : Scheme.{u}) : RigidIndex P X ⥤ SSet.{u} :=
  schemes P X ⋙ components

variable [IsLocallyNoetherian X] (c : P.Covers X)

/-- Regard a scheme with a sufficient family of geometric points as an admissible
constant simplicial scheme. -/
def base : P.Base := P.base (constantBase X) fun _ => c

/-- On a constant row the additional horizontal factor of each transition
is an identity. -/
def diagonalIso (U : RigidIndex P X) :
    (HRR.diagonals (base c)).obj ((constant P X).obj U) ≅ (schemes P X).obj U :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {s t} a => by
    change (𝟙 _ ≫ U.val.map a.unop trivial trivial) ≫ 𝟙 _ =
      𝟙 _ ≫ U.val.map a.unop trivial trivial
    rw [Category.comp_id]

/-- The two diagrams are naturally identified over the ordinary rigid index. -/
def diagramIso : constant P X ⋙ HRR.diagram (base c) ≅ diagram P X :=
  Functor.isoWhiskerRight (NatIso.ofComponents (F := constant P X ⋙ HRR.diagonals (base c))
    (G := schemes P X) (diagonalIso c) fun {U V} i => by
      apply NatTrans.ext
      funext s
      change (overId i).app s.unop.len trivial ≫ 𝟙 _ =
        𝟙 _ ≫ (overId i).app s.unop.len trivial
      rw [Category.id_comp, Category.comp_id]) components

/-- Repeat the rows to compute the type of a constant base on the smaller
ordinary index. -/
def constantIso : etaleType (base c) ≅ Pro.of (diagram P X) := by
  let e := constantEquivalence P X (op ⦋0⦌)
  exact @Pro.strictIso _ _ _ _ (constant P X)
    (Functor.initial_of_adjunction e.toAdjunction) (diagramIso c)

end RigidIndex

namespace HRR

variable {P : PointFamily.{u}} (X : P.Base) (s : SimplexCategoryᵒᵖ)

instance : IsLocallyNoetherian (X.obj.obj s) :=
  LocallyNoetherianLevels.level (X := X.obj) s

/-- The simplicial set of components of one row, indexed by the full hypercovers. -/
def rowDiagram : HRR P X.obj ⥤ SSet.{u} :=
  evaluate P X.obj s ⋙ RigidIndex.diagram P (X.obj.obj s)

/-- The full rigid index computes the same pro-simplicial set at a given row as
the rigid hypercovers of the corresponding scheme. -/
def rowIso : Pro.of (RigidIndex.diagram P (X.obj.obj s)) ≅ Pro.of (rowDiagram X s) :=
  @Pro.reindexIso _ _ (Pro.of (RigidIndex.diagram P (X.obj.obj s))) _ _ _
    (evaluate P X.obj s) (Functor.initial_of_adjunction (evaluationAdjunction P X.obj s))

end HRR

end EtaleHomotopy
