/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedCoverPullback
public import Nyll.EtaleHomotopy.Fibration.PointedType

/-!
# Maps on pointed pro-homotopy types

For a full diagram containing the pullback of the target stage, any
pointed map of hypercovers over the given map of schemes represents
the same class in the source colimit. This defines the pro-map
without choosing transition maps between the pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHR

open PointedHypercover

variable {X Y : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {f : X ⟶ Y}
  {I J : Type (u + 1)} [SmallCategory I] [SmallCategory J]
  (t : T) (D : I ⥤ PointedHR x) (E : J ⥤ PointedHR y)

/-- A diagram contains the pullback of a particular target stage. -/
def ContainsPullback (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y)
    (V : PointedHypercover y) : Prop :=
  ∃ i, (D.obj i).as = pullbackAlong f h V

variable {D} {h : x ≫ f.app (op ⦋0⦌) = y} {V : PointedHypercover y}

theorem ContainsPullback.exists_map (e : ContainsPullback D f h V) :
    ∃ i, Nonempty (MapOver f (D.obj i).as V) := by
  obtain ⟨i, hi⟩ := e
  refine ⟨i, ?_⟩
  rw [hi]
  exact ⟨pullbackProj f h V⟩

variable (D) [IsCofiltered I]

/-- The pointed pro-homotopy type given by a diagram of stages. -/
def typeAlong : Pro.{u + 1, u + 1} HoPointedSSet.{u} :=
  Pro.of (D ⋙ diagram x t)

variable {D} [D.Full]

/-- Maps through a given fiber product all represent the same class. -/
theorem ContainsPullback.exists_class (e : ContainsPullback D f h V) :
    ∃ c : (typeAlong t D).To (pointedHomotopyType.obj (V.stage t)),
      ∀ (j : I) (q : MapOver f (D.obj j).as V),
        c = (typeAlong t D).stage j (pointedHomotopyType.map (q.stage t)) := by
  obtain ⟨i, hi⟩ := e
  obtain ⟨p, hp⟩ : ∃ p : MapOver f (D.obj i).as V,
      ∀ (j : I) (q : MapOver f (D.obj j).as V), ∃ a : (D.obj j).as ⟶ (D.obj i).as,
        stageMap t a ≫ p.stage t = q.stage t := by
    rw [hi]
    exact ⟨pullbackProj f h V, fun _ q => ⟨q.intoPullback h, q.stage_intoPullback h t⟩⟩
  refine ⟨(typeAlong t D).stage i (pointedHomotopyType.map (p.stage t)), fun j q => ?_⟩
  obtain ⟨a, ha⟩ := hp j q
  let b : j ⟶ i := D.preimage ((quotient x).map a)
  have hb : (typeAlong t D).diagram.map b = pointedHomotopyType.map (stageMap t a) :=
    congrArg (diagram x t).map (D.map_preimage ((quotient x).map a))
  refine ((typeAlong t D).stage_refine b (pointedHomotopyType.map (p.stage t))).symm.trans ?_
  apply congrArg ((typeAlong t D).stage j)
  exact (congrArg (· ≫ pointedHomotopyType.map (p.stage t)) hb).trans
    ((pointedHomotopyType.map_comp _ _).symm.trans (congrArg pointedHomotopyType.map ha))

variable {E} [IsCofiltered J]
  (l : ∀ j, ContainsPullback D f h (E.obj j).as)

/-- A base map induces a pro-map if the source diagram contains all
the required pullbacks. -/
def mapAlong : typeAlong t D ⟶ typeAlong t E where
  app j := ((l j).exists_class t).choose
  naturality {j k} a := by
    obtain ⟨i, ⟨p⟩⟩ := (l j).exists_map
    obtain ⟨q, hq⟩ := exists_map (E.map a)
    have e : (typeAlong t E).diagram.map a = pointedHomotopyType.map (stageMap t q) :=
      congrArg (diagram y t).map hq.symm
    refine (congrArg ((typeAlong t D).post ((typeAlong t E).diagram.map a))
      (((l j).exists_class t).choose_spec i p)).trans ?_
    refine ((typeAlong t D).post_stage _ _ _).trans ?_
    refine Eq.trans ?_ (((l k).exists_class t).choose_spec i (p.post q)).symm
    apply congrArg ((typeAlong t D).stage i)
    exact (congrArg (pointedHomotopyType.map (p.stage t) ≫ ·) e).trans
      ((pointedHomotopyType.map_comp _ _).symm.trans
        (congrArg pointedHomotopyType.map (p.stage_post q t).symm))

/-- Computation at any choice of a map over the base morphism. -/
theorem mapAlong_app {i : I} {j : J} (p : MapOver f (D.obj i).as (E.obj j).as) :
    (mapAlong t l).app j = (typeAlong t D).stage i (pointedHomotopyType.map (p.stage t)) :=
  ((l j).exists_class t).choose_spec i p

end EtaleHomotopy.PointedHR
