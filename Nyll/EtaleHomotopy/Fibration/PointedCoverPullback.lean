/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Pullback
public import Nyll.EtaleHomotopy.Fibration.ClassPullback

/-!
# Pullback of pointed simplicial hypercovers

The degree-zero pullback square lifts the marked vertex canonically.
Every pointed map of covers over a given base map factors through this
pullback by a pointed map over the identity. Its effect on diagonal
simplicial sets factors the same way.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHypercover

variable {X Y Z : SimplicialObject Scheme.{u}} {T : Scheme.{u}}
  {x : T ⟶ X _⦋0⦌} {y : T ⟶ Y _⦋0⦌} {z : T ⟶ Z _⦋0⦌}
  {U : PointedHypercover x} {V : PointedHypercover y} {W : PointedHypercover z}
  {f : X ⟶ Y} {g : Y ⟶ Z}

/-- A map over a specified simplicial base morphism, respecting the marked lifts. -/
structure MapOver (f : X ⟶ Y) (U : PointedHypercover x) (V : PointedHypercover y) where
  /-- Map of ordinary hypercovers. -/
  map : U.cover.Hom V.cover f
  /-- Compatibility of the chosen vertices. -/
  over : U.lift ≫ map.diagonal.app (op ⦋0⦌) = V.lift

namespace MapOver

/-- Pointed maps over the identity give maps over a specified base. -/
def ofHom {U' : PointedHypercover x} (p : U ⟶ U') : MapOver (𝟙 X) U U' :=
  ⟨p.val.down, p.property⟩

/-- Composition over the composite base map. -/
def comp (p : MapOver f U V) (q : MapOver g V W) : MapOver (f ≫ g) U W where
  map := p.map.comp q.map
  over := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ q.map.diagonal.app (op ⦋0⦌)) p.over).trans q.over)

/-- Postcompose by a pointed refinement in the target category. -/
def post {V' : PointedHypercover y} (p : MapOver f U V) (q : V ⟶ V') : MapOver f U V' :=
  ⟨(p.comp (ofHom q)).map.changeBase (Category.comp_id _), (p.comp (ofHom q)).over⟩

/-- Map on the pointed simplicial sets of components. -/
def stage (p : MapOver f U V) (t : T) : U.stage t ⟶ V.stage t :=
  stageMapOver p.map p.over t

theorem stage_comp (p : MapOver f U V) (q : MapOver g V W) (t : T) :
    (p.comp q).stage t = p.stage t ≫ q.stage t :=
  Under.UnderMorphism.ext (components.map_comp p.map.diagonal q.map.diagonal)

theorem stage_post {V' : PointedHypercover y} (p : MapOver f U V) (q : V ⟶ V') (t : T) :
    (p.post q).stage t = p.stage t ≫ stageMap t q :=
  p.stage_comp (ofHom q) t

theorem stage_ofHom {U' : PointedHypercover x} (p : U ⟶ U') (t : T) :
    (ofHom p).stage t = stageMap t p := rfl

end MapOver

open SimplicialHypercover (isPullback_proj)

/-- Pull back the hypercover and the marked lift. -/
def pullbackAlong (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) (V : PointedHypercover y) :
    PointedHypercover x where
  cover := SimplicialHypercover.pullbackAlong f V.cover
  lift := (isPullback_proj f V.cover (op ⦋0⦌) 0).lift V.lift x (V.over.trans h.symm)
  over := (isPullback_proj f V.cover (op ⦋0⦌) 0).lift_snd _ _ _

/-- The pulled-back marked lift projects to the original one. -/
def pullbackProj (f : X ⟶ Y) (h : x ≫ f.app (op ⦋0⦌) = y) (V : PointedHypercover y) :
    MapOver f (pullbackAlong f h V) V :=
  ⟨SimplicialHypercover.pullbackProj f V.cover,
    (isPullback_proj f V.cover (op ⦋0⦌) 0).lift_fst _ _ _⟩

variable (h : x ≫ f.app (op ⦋0⦌) = y)

/-- The map to a pullback respects the marked lift. -/
def MapOver.intoPullback (p : MapOver f U V) : U ⟶ pullbackAlong f h V := by
  refine ⟨⟨p.map.intoPullback⟩, ?_⟩
  apply (isPullback_proj f V.cover (op ⦋0⦌) 0).hom_ext
  · exact (Category.assoc _ _ _).trans
      ((congrArg (U.lift ≫ ·) (p.map.intoPullback_proj (op ⦋0⦌) 0)).trans
        (p.over.trans (pullbackProj f h V).over.symm))
  · have e := ((p.map.intoPullback.app (op ⦋0⦌)).w 0 trivial).trans (Category.comp_id _)
    exact (Category.assoc _ _ _).trans
      ((congrArg (U.lift ≫ ·) e).trans (U.over.trans (pullbackAlong f h V).over.symm))

theorem MapOver.stage_intoPullback (p : MapOver f U V) (t : T) :
    stageMap t (p.intoPullback h) ≫ (pullbackProj f h V).stage t = p.stage t := by
  apply Under.UnderMorphism.ext
  have e : p.map.intoPullback.diagonal ≫ (SimplicialHypercover.pullbackProj f V.cover).diagonal =
      p.map.diagonal := by
    apply NatTrans.ext
    funext s
    exact p.map.intoPullback_proj s s.unop.len
  exact (components.map_comp _ _).symm.trans (congrArg components.map e)

end EtaleHomotopy.PointedHypercover
