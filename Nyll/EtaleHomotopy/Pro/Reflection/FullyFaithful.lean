/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Reflection.Adjunction
public import Nyll.EtaleHomotopy.TopologicalType.Faithful
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Fully faithful inclusions and idempotence of pro-completion

A fully faithful functor stays fully faithful on pro-objects. In
particular the counit of completion is invertible for such inclusions.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : D ⥤ C) [F.Full] [F.Faithful]

theorem mapTo_bijective (X : Pro.{w, t} D) (T : D) :
    Function.Bijective (mapTo F X (T := T)) := by
  refine ⟨mapTo_injective F X T, ?_⟩
  intro x
  obtain ⟨i, g, rfl⟩ := (mapObj F X).exists_stage x
  refine ⟨X.stage i (F.preimage g), ?_⟩
  exact congrArg ((mapObj F X).stage i) (F.map_preimage g)

/-- Lift a map of the image diagrams through a fully faithful functor. -/
def mapPreimage {X Y : Pro.{w, t} D} (g : (map F).obj X ⟶ (map F).obj Y) : X ⟶ Y where
  app j := (Equiv.ofBijective _ (mapTo_bijective F X (Y.diagram.obj j))).symm (g.app j)
  naturality {i j} a := by
    apply mapTo_injective F X (Y.diagram.obj j)
    rw [mapTo_post]
    have h (k : Y.I) := (Equiv.ofBijective _ (mapTo_bijective F X (Y.diagram.obj k)))
      |>.apply_symm_apply (g.app k)
    exact (congrArg ((mapObj F X).post (F.map (Y.diagram.map a))) (h i)).trans
      ((g.naturality a).trans (h j).symm)

theorem map_mapPreimage {X Y : Pro.{w, t} D} (g : (map F).obj X ⟶ (map F).obj Y) :
    (map F).map (mapPreimage F g) = g :=
  hom_ext fun j ↦ (Equiv.ofBijective _ (mapTo_bijective F X (Y.diagram.obj j))).apply_symm_apply
    (g.app j)

instance map_full : (map.{w, t} F).Full where
  map_surjective g := ⟨mapPreimage F g, map_mapPreimage F g⟩

namespace Reflection

variable [∀ S : C, IsCofiltered (StructuredArrow S F)]

/-- A completed system is unchanged by inclusion followed by completion. -/
def counitIso :
    Pro.map F ⋙ completion.{w} F ≅ 𝟭 _ :=
  asIso (adjunction F).counit

/-- Completing a second time gives the same functor up to natural isomorphism. -/
def idempotent :
    completion.{w} F ⋙ Pro.map F ⋙ completion F ≅ completion F :=
  Functor.isoWhiskerLeft _ (counitIso F) ≪≫ (completion F).rightUnitor

end Reflection

end EtaleHomotopy.Pro
