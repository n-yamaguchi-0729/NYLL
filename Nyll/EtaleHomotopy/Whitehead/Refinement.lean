/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.StageSquare

/-!
# Strict realizations of refinement squares

Realize both transitions by pointed simplicial maps. Their classes
are prescribed by the transitions of the given diagrams, conjugated
by the graph projections on the target side.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open PointedSSet Coskeleton

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (s r : Stage f)

/-- A refinement together with a strictly commuting square of graph models. -/
structure Refinement extends Square s r where
  /-- A concrete left transition. -/
  src : s.X ⟶ r.X
  /-- A concrete right transition. -/
  tgt : s.B ⟶ r.B
  /-- The models commute on the nose. -/
  strict : s.inc ≫ tgt = src ≫ r.inc
  /-- The left transition has the prescribed class. -/
  src_spec : quotient.map src = singularQuotient.map (P.diagram.map left).hom
  /-- The right transition has the prescribed class after projection. -/
  tgt_spec : quotient.map tgt ≫ r.projectionIso.hom =
    s.projectionIso.hom ≫ singularQuotient.map (Q.diagram.map right).hom

variable {s r}

theorem Square.realize (p : Square s r) :
    ∃ d : Refinement s r, d.toSquare = p := by
  obtain ⟨u, hu⟩ := exists_representative (P.diagram.map p.left).hom
  have e : s.a.hom ≫ (Q.diagram.map p.right).hom =
      (P.diagram.map p.left).hom ≫ r.a.hom := congrArg connectedInclusion.map p.comm
  have h : quotient.map s.map ≫ singularQuotient.map (Q.diagram.map p.right).hom =
      quotient.map u ≫ quotient.map r.map := by
    erw [s.map_spec, r.map_spec, hu, ← singularQuotient.map_comp, e, singularQuotient.map_comp]
    rfl
  obtain ⟨v, hv, hv'⟩ := Graph.exists_square s.map r.map u
    (singularQuotient.map (Q.diagram.map p.right).hom) h
  exact ⟨⟨p, u, v, hv, hu, hv'⟩, rfl⟩

namespace Refinement

/-- Consecutive strict refinements compose without new choices. -/
def comp {b : Stage f} (p : Refinement b s) (q : Refinement s r) : Refinement b r where
  toSquare := p.toSquare.comp q.toSquare
  src := p.src ≫ q.src
  tgt := p.tgt ≫ q.tgt
  strict := by rw [← Category.assoc, p.strict, Category.assoc, q.strict, Category.assoc]
  src_spec := by
    erw [quotient.map_comp, p.src_spec, q.src_spec, ← singularQuotient.map_comp]
    exact congrArg (fun g ↦ singularQuotient.map (connectedInclusion.map g))
      (P.diagram.map_comp p.left q.left).symm
  tgt_spec := by
    erw [quotient.map_comp, Category.assoc, q.tgt_spec, ← Category.assoc, p.tgt_spec,
      Category.assoc, ← singularQuotient.map_comp]
    exact congrArg (fun g ↦ b.projectionIso.hom ≫ singularQuotient.map (connectedInclusion.map g))
      (Q.diagram.map_comp p.right q.right).symm

end Refinement

end EtaleHomotopy.Whitehead.Stage
