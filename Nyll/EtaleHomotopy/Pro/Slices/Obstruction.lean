/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.FiberComparison

/-!
# Obstruction classes and torsors of solutions on a slice

A lifting problem gives an obstruction in a contravariant functor of
abelian groups. When this obstruction vanishes, the set of solutions
is a torsor for another such functor. We first record the equations
at a single object and the effect of passing to a common refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s r r'

namespace EtaleHomotopy.Pro.Slice

/-- A natural obstruction class and, wherever it vanishes, a simply
transitive action on solutions. No choice of a base solution is needed. -/
structure Obstruction {J : Type u} [Category.{v} J]
    (A : Jᵒᵖ ⥤ AddCommGrpCat.{r}) (B : Jᵒᵖ ⥤ AddCommGrpCat.{r'}) (F : Jᵒᵖ ⥤ Type s) where
  /-- The obstruction evaluated on a test object. -/
  obstruction (V : J) : B.obj (op V)
  /-- The obstruction restricts to the obstruction on the new object. -/
  obstruction_map {V W : J} (l : V ⟶ W) :
    B.map l.op (obstruction W) = obstruction V
  /-- Vanishing of the obstruction is equivalent to solvability. -/
  nonempty_iff (V : J) : Nonempty (F.obj (op V)) ↔ obstruction V = 0
  /-- Translate a solution by an element of the acting group. -/
  translate (V : J) : A.obj (op V) → F.obj (op V) → F.obj (op V)
  /-- Translation by zero has no effect. -/
  translate_zero (V : J) (x : F.obj (op V)) : translate V 0 x = x
  /-- Two translations compose by addition. -/
  translate_add (V : J) (a b : A.obj (op V)) (x : F.obj (op V)) :
    translate V (a + b) x = translate V a (translate V b x)
  /-- After fixing one solution, translation identifies all solutions with the group. -/
  translate_bijective (V : J) (x : F.obj (op V)) :
    Function.Bijective (fun a ↦ translate V a x)
  /-- Restriction commutes with translation. -/
  translate_map {V W : J} (l : V ⟶ W) (a : A.obj (op W)) (x : F.obj (op W)) :
    F.map l.op (translate W a x) = translate V (A.map l.op a) (F.map l.op x)

namespace Obstruction

variable {C : Type u} [Category.{v} C] {S : C} (P : Pro.{w, t} C) {i : P.I}
  (b : P.diagram.obj i ⟶ S) (A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r})
  (F : (Over S)ᵒᵖ ⥤ Type s)

/-- Solutions over the pro-object with a chosen map to the base. -/
abbrev solutions := (extendSet F).obj (op (overStage P b))

/-- An element of the abelian group colimit, given at a refinement. -/
def groupAt (j : Over i) (x : A.obj (op ((overStage P b).diagram.obj j))) :
    Fiber.group P b A :=
  colimit.ι (Fiber.diagram P b A) (op j) (ULift.up x)

theorem groupAt_zero (j : Over i) : groupAt P b A j 0 = 0 :=
  map_zero (colimit.ι (Fiber.diagram P b A) (op j)).hom

theorem exists_groupAt (x : Fiber.group P b A) :
    ∃ (j : Over i), ∃ a, groupAt P b A j a = x := by
  obtain ⟨j, a, h⟩ := Fiber.exists_rep P b x
  exact ⟨j, a.down, h⟩

theorem groupAt_refine {j k : Over i} (l : k ⟶ j)
    (a : A.obj (op ((overStage P b).diagram.obj j))) :
    groupAt P b A k (A.map ((overStage P b).diagram.map l).op a) = groupAt P b A j a :=
  ConcreteCategory.congr_hom (colimit.w (Fiber.diagram P b A) l.op) (ULift.up a)

theorem exists_refine_of_groupAt_eq {j : Over i}
    {a a' : A.obj (op ((overStage P b).diagram.obj j))}
    (h : groupAt P b A j a = groupAt P b A j a') :
    ∃ (k : Over i) (l : k ⟶ j), A.map ((overStage P b).diagram.map l).op a =
      A.map ((overStage P b).diagram.map l).op a' := by
  have : PreservesFilteredColimitsOfSize.{t, max w t} (forget AddCommGrpCat.{max w t r}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t r, max w t r} _
  let D := Fiber.diagram P b A
  obtain ⟨k, p, q, he⟩ := (Concrete.colimit_rep_eq_iff_exists D
    (i := op j) (j := op j) (ULift.up a) (ULift.up a')).mp h
  obtain ⟨m, l, hl⟩ := IsCofilteredOrEmpty.cone_maps p.unop q.unop
  refine ⟨m, l ≫ p.unop, ?_⟩
  have e : D.map (l ≫ p.unop).op (ULift.up a) = D.map (l ≫ p.unop).op (ULift.up a') := by
    calc
      _ = D.map l.op (D.map p (ULift.up a)) :=
        ConcreteCategory.congr_hom (D.map_comp p l.op) _
      _ = D.map l.op (D.map q (ULift.up a')) := congrArg (D.map l.op) he
      _ = D.map (l ≫ q.unop).op (ULift.up a') :=
        (ConcreteCategory.congr_hom (D.map_comp q l.op) _).symm
      _ = _ := by rw [hl]
  exact congrArg ULift.down e

theorem exists_refine_of_elementAt_eq {j : Over i}
    {x y : F.obj (op ((overStage P b).diagram.obj j))}
    (h : elementAt F (overStage P b) j x = elementAt F (overStage P b) j y) :
    ∃ (k : Over i) (l : k ⟶ j), F.map ((overStage P b).diagram.map l).op x =
      F.map ((overStage P b).diagram.map l).op y := by
  obtain ⟨k, p, q, he⟩ := (elementAt_eq_iff F (overStage P b) x y).mp h
  obtain ⟨m, l, hl⟩ := IsCofilteredOrEmpty.cone_maps p q
  let D := (overStage P b).diagram.op ⋙ F
  refine ⟨m, l ≫ p, ?_⟩
  calc
    _ = D.map l.op (D.map p.op x) := ConcreteCategory.congr_hom (D.map_comp p.op l.op) _
    _ = D.map l.op (D.map q.op y) := congrArg (D.map l.op) he
    _ = D.map (l ≫ q).op y := (ConcreteCategory.congr_hom (D.map_comp q.op l.op) _).symm
    _ = _ := congrArg (fun p ↦ D.map (Quiver.Hom.op p) y) hl.symm

end Obstruction

end EtaleHomotopy.Pro.Slice
