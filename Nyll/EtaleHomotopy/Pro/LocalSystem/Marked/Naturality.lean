/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Embedding

/-!
# The fiber description commutes with pro-morphisms

Represent just the component needed to pull back a single class by a
pointed map over the base. After forgetting the point this represents
the same component in the ordinary slice comparison.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite

universe w t u

namespace EtaleHomotopy.ProSSet.Marked

open LocalSystem

variable {P Q : Pro.{w, t} PointedSSet.{u}} {S : PointedSSet.{u}} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S}
  {M : AddCommGrpCat.{u}} {q : ℕ} (a : BasedClass M q S) (f : P ⟶ Q)
  (h : f.pull (Q.stage j c) = P.stage i b)

include h in
/-- Compatibility over the pointed base implies compatibility after forgetting the point. -/
theorem forget_over :
    ((Pro.map forgetPointedSSet).map f).pull
      (((Pro.map forgetPointedSSet).obj Q).stage j c.right) =
        ((Pro.map forgetPointedSSet).obj P).stage i b.right :=
  (Pro.mapTo_pull forgetPointedSSet f (Q.stage j c)).symm.trans
    (congrArg (Pro.mapTo forgetPointedSSet P) h)

/-- The pullback between the two groups computed in the slice. -/
abbrev map : group Q c a ⟶ group P b a :=
  Pro.Slice.pullback (sliceCoefficients.{max w t} q a.system)
    ((Pro.map forgetPointedSSet).map f) (forget_over f h)

variable {u : Over i} {v : Over j}
  (l : (Pro.Slice.overStage P b).diagram.obj u ⟶ (Pro.Slice.overStage Q c).diagram.obj v)
  (hl : P.stage u.left l.left = f.app v.left)

include hl in
/-- Computation on representatives in the pointed slice. -/
theorem map_ι (x : (diagram Q c a).obj (op v)) :
    map a f h (colimit.ι (diagram Q c a) (op v) x) =
      colimit.ι (diagram P b a) (op u)
        ((sliceCoefficients.{max w t} q a.system).map
          ((Over.post forgetPointedSSet).map l).op x) := by
  let F := sliceCoefficients.{max w t} q a.system
  have he := Pro.Slice.ι_pullback F ((Pro.map forgetPointedSSet).map f)
    (forget_over f h) (u := u) (v := v) ((Over.post forgetPointedSSet).map l)
    (congrArg (Pro.mapTo forgetPointedSSet P) hl)
  exact congrArg (fun g : (diagram Q c a).obj (op v) ⟶ group P b a ↦ g x) he

/-- Pullback of the ordinary class agrees with pullback of the marked class. -/
theorem toClass_map (x : group Q c a) :
    toClass P b a (map a f h x) =
      (markedCohomology M q).map f.op (toClass Q c a x) := by
  obtain ⟨v, z, rfl⟩ := exists_ι Q c a x
  obtain ⟨u, l, hl⟩ := Pro.Slice.exists_over_stage f h v
  erw [map_ι a f h l hl, toClass_ι P b a u, toClass_ι Q c a v, classAt, classAt,
    markedCohomology_map_stage P f hl]
  exact congrArg (markedClassAt P u.left)
    (a.overValue_pull.{max w t} l.left (Over.w l) z).symm

end EtaleHomotopy.ProSSet.Marked
