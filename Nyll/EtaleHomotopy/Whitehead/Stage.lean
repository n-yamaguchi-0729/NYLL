/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Representatives
public import Nyll.EtaleHomotopy.Whitehead.GraphSquare
public import Nyll.EtaleHomotopy.Whitehead.RealizedModel

/-!
# A monomorphism at each stage of a connected pro-map

Represent one component of the pro-map by an arrow in the homotopy
category. Choose a map of singular models in its homotopy class and
take its graph. The resulting inclusion presents the original arrow
with preconnected source and target.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t u

namespace EtaleHomotopy.Whitehead

open PointedSSet Coskeleton

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} (f : P ⟶ Q)

/-- One representative of a component of a pro-map. -/
structure Stage where
  /-- Index at the source. -/
  i : P.I
  /-- Index at the target. -/
  j : Q.I
  /-- The arrow in the connected homotopy category. -/
  a : P.diagram.obj i ⟶ Q.diagram.obj j
  /-- This arrow represents the specified component. -/
  rep : P.stage i a = f.app j

namespace Stage

/-- Any prescribed target index can be used. -/
theorem exists_at (j : Q.I) : ∃ r : Stage f, r.j = j := by
  obtain ⟨i, a, ha⟩ := f.exists_stage j
  exact ⟨⟨i, j, a, ha⟩, rfl⟩

variable {f} (r : Stage f)

/-- The source model. -/
abbrev X : PointedSSet.{u} := singularModel (P.diagram.obj r.i).obj

/-- The target model before taking the graph. -/
abbrev Y : PointedSSet.{u} := singularModel (Q.diagram.obj r.j).obj

/-- A map of models representing this component. -/
def map : r.X ⟶ r.Y := (exists_representative r.a.hom).choose

theorem map_spec : quotient.map r.map = singularQuotient.map r.a.hom :=
  (exists_representative r.a.hom).choose_spec

/-- The ambient space in the graph presentation. -/
abbrev B : PointedSSet.{u} := Graph.target r.X r.Y

/-- The inclusion used in relative extension problems. -/
abbrev inc : r.X ⟶ r.B := Graph.inclusion r.map

/-- The source of the inclusion represents the original source stage. -/
def sourceIso : (P.diagram.obj r.i).obj ≅ pointedHomotopyType.obj r.X :=
  comparisonIso.app _

/-- The projection forgets a contractible coordinate. -/
def projectionIso : quotient.obj r.B ≅ quotient.obj r.Y :=
  asIso (quotient.map (Graph.projection r.X r.Y))

/-- The ambient space represents the original target stage. -/
def targetIso : (Q.diagram.obj r.j).obj ≅ pointedHomotopyType.obj r.B :=
  comparisonIso.app _ ≪≫ (toLocalization.mapIso r.projectionIso).symm

instance preconnected : r.B.right.IsPreconnected :=
  isPreconnected_model (T := Q.diagram.obj r.j) r.targetIso

@[reassoc]
theorem inclusion_square :
    r.a.hom ≫ r.targetIso.hom = r.sourceIso.hom ≫ pointedHomotopyType.map r.inc := by
  apply (cancel_mono (toLocalization.mapIso r.projectionIso).hom).mp
  erw [Category.assoc, targetIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Category.assoc]
  change r.a.hom ≫ (comparisonIso.app _).hom = r.sourceIso.hom ≫
    pointedHomotopyType.map r.inc ≫ pointedHomotopyType.map (Graph.projection r.X r.Y)
  erw [← pointedHomotopyType.map_comp, Graph.inclusion_projection]
  exact model_naturality r.map_spec

end Stage

end EtaleHomotopy.Whitehead
