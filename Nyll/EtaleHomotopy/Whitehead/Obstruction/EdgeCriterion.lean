/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.GraphCriterion
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.ConstantWall
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.EdgeStage
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Test

/-!
# Reduction to extension with a prescribed edge cocycle

A diagonal on the fundamental groups settles the degree-one condition
for each graph pair. For equality of classes, first arrange that the
restrictions agree on the nose. The resulting cylinder problem has a
stationary wall and admits the same reduction to the higher skeleta.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

universe w t u

namespace EtaleHomotopy.Whitehead

open PointedSSet RelativeCylinder

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  {G : Type u} [Group G]

/-- A cocycle on the target suffices to start the two extension problems. -/
def EdgeCriterion (f : P ⟶ Q) {K : SSet.{u}} (c : EdgeCocycle G K) : Prop :=
  ∀ (k : Test) (r : Stage f) (a : k.sub r ⟶ K) (b : EdgeCocycle G (k.space r)),
    b.pullback (k.inclusion r) = c.pullback a → k.Solvable a

namespace Stage

variable (r : Stage f) (h : ProHoPointedSSet.CohomologicalEquivalence f)
  {K : PointedSSet.{u}} (c : EdgeCocycle G K.right) (hc : EdgeCriterion f c)

include h hc

theorem extends_of_edge : r.Extends (quotient.obj K) := by
  intro x
  obtain ⟨a, rfl⟩ := quotient.map_surjective (X := r.X) (Y := K) x
  obtain ⟨s, d, b, hb⟩ := r.exists_edge_extension h (c.pullback a.right)
  have e : Test.graph.Solvable (r := r) a.right :=
    Test.Solvable.of_refinement .graph d a.right
      (hc .graph s _ b hb)
  obtain ⟨s, d, g, hg⟩ := e
  change s.inc.right ≫ g = (d.src ≫ a).right at hg
  have hw : s.B.hom ≫ g = K.hom := by
    erw [← Under.w s.inc, Category.assoc, hg, Under.w (d.src ≫ a)]
  refine ⟨s, d, quotient.map (Under.homMk g hw : s.B ⟶ K), ?_⟩
  erw [← quotient.map_comp, ← quotient.map_comp]
  exact congrArg quotient.map (Under.UnderMorphism.ext hg)

theorem separates_strict (u v : r.B ⟶ K) (e : r.inc ≫ u = r.inc ≫ v) :
    ∃ (s : Stage f) (d : Refinement s r),
      quotient.map d.tgt ≫ quotient.map u = quotient.map d.tgt ≫ quotient.map v := by
  have he : (c.pullback u.right).pullback r.inc.right =
      (c.pullback v.right).pullback r.inc.right :=
    congrArg (fun a ↦ c.pullback (forgetPointedSSet.map a)) e
  obtain ⟨s, d, p, hp, hi⟩ := r.exists_edge_gauge h _ _ he
  obtain ⟨w, hw⟩ := exists_fixedSide_cocycle e d.incSquare c p hp hi
  have he' : Test.cylinder.Solvable (r := r) (fixedSide e) :=
    Test.Solvable.of_refinement .cylinder d (fixedSide e)
      (hc .cylinder s _ w hw)
  obtain ⟨s, d, g, hg⟩ := he'
  refine ⟨s, d, ?_⟩
  rw [← quotient.map_comp, ← quotient.map_comp]
  exact quotient_eq_of_sideExtension d.incSquare u v (fixedHomotopy e) g hg

theorem separates_of_edge [SSet.KanComplex K.right] : r.Separates (quotient.obj K) := by
  intro x y e
  obtain ⟨v, rfl⟩ := quotient.map_surjective (X := r.B) (Y := K) y
  obtain ⟨u, he, hu⟩ := exists_strict_extension r.inc x (r.inc ≫ v)
    (e.trans (quotient.map_comp _ _).symm)
  rw [← hu]
  exact r.separates_strict h c hc u v he

end Stage

end EtaleHomotopy.Whitehead
