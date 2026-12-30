/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.Components
public import Nyll.EtaleHomotopy.Pro.Extension.Functor

/-!
# Pulling a contravariant functor on a slice back to a pro-object

Represent the structure class by a map to the base at a single stage
and extend the functor on the system of all refinements. Restricting
pro-morphisms over the base gives pullback maps on these colimits.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe w t v u v' u'

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C} {D : Type u'} [Category.{v'} D]
  [HasFilteredColimitsOfSize.{t, max w t} D] (F : (Over S)ᵒᵖ ⥤ D)

variable {X Y Z : Pro.{w, t} C} {i : X.I} {j : Y.I} {k : Z.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S} {c : Z.diagram.obj k ⟶ S}

/-- Continuous extension to a system with a chosen representative of
its map to the base. -/
noncomputable def value (X : Pro.{w, t} C) {i : X.I} (a : X.diagram.obj i ⟶ S) : D :=
  extendObj F (overStage X a)

/-- A map over the base defines a contravariant map on values. -/
noncomputable def pullback (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a) :
    value F Y b ⟶ value F X a :=
  extendMap F (restrict f h)

/-- Pullback along the identity map. -/
@[simp]
theorem pullback_id (a : X.diagram.obj i ⟶ S) :
    pullback F (𝟙 X) (Hom.id_pull (X.stage i a)) = 𝟙 _ := by
  unfold pullback
  rw [restrict_id, extendMap_id]
  rfl

/-- Pullback along a composite of pro-morphisms. -/
theorem pullback_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f.pull (Y.stage j b) = X.stage i a) (h' : g.pull (Z.stage k c) = Y.stage j b) :
    pullback F (f ≫ g) (comp_over f g h h') = pullback F g h' ≫ pullback F f h := by
  unfold pullback
  rw [restrict_comp f g h h', extendMap_comp]
  rfl

/-- Pullback is computed using any representative compatible with the base map. -/
theorem ι_pullback (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a)
    {u : Over i} {v : Over j}
    (l : (overStage X a).diagram.obj u ⟶ (overStage Y b).diagram.obj v)
    (hl : X.stage u.left l.left = f.app v.left) :
    extendι F (overStage Y b) v ≫ pullback F f h =
      F.map l.op ≫ extendι F (overStage X a) u := by
  unfold pullback
  erw [extendι_map, restrict_app f h l hl, extendClass_stage]

end EtaleHomotopy.Pro.Slice
