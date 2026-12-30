/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.OverStage

/-!
# Restriction of pro-morphisms to a slice

A map of pro-objects commuting with given maps to the same base
restricts to a map between the corresponding diagrams over the base.
This construction is compatible with identity and composition.
-/

@[expose] public section

open CategoryTheory

universe w t v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C] {S : C}

variable {X Y Z : Pro.{w, t} C} {i : X.I} {j : Y.I} {k : Z.I}
  {a : X.diagram.obj i ⟶ S} {b : Y.diagram.obj j ⟶ S} {c : Z.diagram.obj k ⟶ S}

/-- Restrict a pro-morphism over a fixed base to a map of diagrams in
the slice by passing to the two cofinal systems of refinements. -/
noncomputable def restrict (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a) :
    overStage X a ⟶ overStage Y b :=
  lift (((X.reindexInv (Over.forget i)).comp f).comp (Y.reindexHom (Over.forget j))) (by
    erw [Hom.comp_pull, reindexHom_pull_structureClass, Hom.comp_pull, h, reindexInv_pull_stage])

/-- The restricted map is the original one conjugated by the changes
of index. -/
theorem map_restrict (f : X ⟶ Y) (h : f.pull (Y.stage j b) = X.stage i a) :
    (map (Over.forget S)).map (restrict f h) =
      ((X.reindexInv (Over.forget i)).comp f).comp (Y.reindexHom (Over.forget j)) :=
  map_lift _ _

/-- The identity restricts to the identity. -/
@[simp]
theorem restrict_id (a : X.diagram.obj i ⟶ S) :
    restrict (𝟙 X) (Hom.id_pull (X.stage i a)) = 𝟙 (overStage X a) := by
  apply map_injective
  dsimp only
  rw [(map (Over.forget S)).map_id, map_restrict]
  change ((X.reindexInv (Over.forget i)).comp (Hom.id X)).comp _ = _
  rw [Hom.comp_id, reindexInv_hom]
  rfl

/-- The composite still commutes with the base maps. -/
theorem comp_over (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f.pull (Y.stage j b) = X.stage i a) (h' : g.pull (Z.stage k c) = Y.stage j b) :
    (f ≫ g).pull (Z.stage k c) = X.stage i a := by
  erw [Hom.comp_pull f g, h', h]

/-- Restriction is compatible with composition. -/
theorem restrict_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : f.pull (Y.stage j b) = X.stage i a) (h' : g.pull (Z.stage k c) = Y.stage j b) :
    restrict (f ≫ g) (comp_over f g h h') = restrict f h ≫ restrict g h' := by
  apply map_injective
  dsimp only
  rw [Functor.map_comp, map_restrict, map_restrict, map_restrict]
  change ((X.reindexInv (Over.forget i)).comp (f.comp g)).comp (Z.reindexHom (Over.forget k)) =
    (((X.reindexInv (Over.forget i)).comp f).comp (Y.reindexHom (Over.forget j))).comp
      (((Y.reindexInv (Over.forget j)).comp g).comp (Z.reindexHom (Over.forget k)))
  rw [← Hom.assoc, ← Hom.assoc, ← Hom.assoc, Hom.assoc _ (Y.reindexHom _),
    reindexHom_inv, Hom.comp_id]

end EtaleHomotopy.Pro.Slice
