/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Fiber
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

/-!
# A fiber after passage to a pro-object

Classes are compared after a common refinement. Equalizing the two maps
to the stage defining the section ensures the comparison takes place
in a single fiber.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t v u s r

namespace EtaleHomotopy.Pro.Slice.Fiber

variable {C : Type u} [Category.{v} C] {S : C} {F G : Cᵒᵖ ⥤ Type s}
  {e : F ⟶ G} {z : G.obj (op S)} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  (B : Fiber e z A) (P : Pro.{w, t} C) {i : P.I} (b : P.diagram.obj i ⟶ S)

theorem atStage_eq_of_ι_eq {j k : Over i} (x : (diagram P b A).obj (op j))
    (y : (diagram P b A).obj (op k))
    (h : colimit.ι (diagram P b A) (op j) x = colimit.ι (diagram P b A) (op k) y) :
    B.atStage P b j x = B.atStage P b k y := by
  have : PreservesFilteredColimitsOfSize.{t, max w t} (forget AddCommGrpCat.{max w t r}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t r, max w t r} _
  obtain ⟨l, p, q, he⟩ := (Concrete.colimit_rep_eq_iff_exists (diagram P b A) x y).mp h
  rw [← B.atStage_map P b p.unop x, ← B.atStage_map P b q.unop y]
  exact congrArg (B.atStage P b l.unop) he

theorem ι_eq_of_atStage_eq {j k : Over i} (x : (diagram P b A).obj (op j))
    (y : (diagram P b A).obj (op k)) (h : B.atStage P b j x = B.atStage P b k y) :
    colimit.ι (diagram P b A) (op j) x = colimit.ι (diagram P b A) (op k) y := by
  obtain ⟨m, p, q, hm⟩ := (elementAt_eq_iff F P _ _).mp h
  obtain ⟨n, l, hl⟩ := IsCofilteredOrEmpty.cone_maps (p ≫ j.hom) (q ≫ k.hom)
  let v : Over i := Over.mk (l ≫ p ≫ j.hom)
  let a : v ⟶ j := Over.homMk (l ≫ p) (Category.assoc _ _ _)
  let d : v ⟶ k := Over.homMk (l ≫ q) ((Category.assoc _ _ _).trans hl.symm)
  have he : (diagram P b A).map a.op x = (diagram P b A).map d.op y := by
    apply ULift.ext
    apply B.inj ((overStage P b).diagram.obj v)
    refine (B.naturality ((overStage P b).diagram.map a) x.down).symm.trans ?_
    refine Eq.trans ?_ (B.naturality ((overStage P b).diagram.map d) y.down)
    change F.map (P.diagram.map (l ≫ p)).op _ = F.map (P.diagram.map (l ≫ q)).op _
    rw [P.diagram.map_comp, P.diagram.map_comp, op_comp, op_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    exact congrArg (F.map (P.diagram.map l).op) hm
  rw [← colimit.w (diagram P b A) a.op, ← colimit.w (diagram P b A) d.op,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, he]

/-- Group colimit over the slice with an adequate universe for all refinements. -/
abbrev group (A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}) : AddCommGrpCat.{max w t r} :=
  value (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) P b

theorem exists_rep (x : group P b A) :
    ∃ (j : Over i), ∃ v, colimit.ι (diagram P b A) (op j) v = x := by
  have : PreservesFilteredColimitsOfSize.{t, max w t} (forget AddCommGrpCat.{max w t r}) :=
    preservesFilteredColimitsOfSize_of_univLE.{max w t r, max w t r} _
  obtain ⟨j, v, h⟩ := Concrete.colimit_exists_rep (diagram P b A) x
  exact ⟨j.unop, v, h⟩

/-- Send a group element over the pro-object to its class in the total set. -/
def toSet (x : group P b A) : (extendSet F).obj (op P) :=
  B.atStage P b (exists_rep P b x).choose (exists_rep P b x).choose_spec.choose

theorem toSet_ι (j : Over i) (x : (diagram P b A).obj (op j)) :
    B.toSet P b (colimit.ι (diagram P b A) (op j) x) = B.atStage P b j x :=
  B.atStage_eq_of_ι_eq P b _ _ (exists_rep P b _).choose_spec.choose_spec

theorem toSet_injective : Function.Injective (B.toSet P b) := by
  intro x y h
  obtain ⟨j, a, rfl⟩ := exists_rep P b x
  obtain ⟨k, d, rfl⟩ := exists_rep P b y
  rw [toSet_ι, toSet_ι] at h
  exact B.ι_eq_of_atStage_eq P b a d h

theorem toSet_app (x : group P b A) :
    (extendSetMap e).app (op P) (B.toSet P b x) = elementAt G P i (G.map b.op z) := by
  obtain ⟨j, v, rfl⟩ := exists_rep P b x
  rw [toSet_ι, atStage_app]

theorem exists_toSet (x : (extendSet F).obj (op P))
    (h : (extendSetMap e).app (op P) x = elementAt G P i (G.map b.op z)) :
    ∃ y, B.toSet P b y = x := by
  obtain ⟨j, v, hv⟩ := B.exists_atStage P b x h
  exact ⟨colimit.ι (diagram P b A) (op j) v, (B.toSet_ι P b j v).trans hv⟩

end EtaleHomotopy.Pro.Slice.Fiber
