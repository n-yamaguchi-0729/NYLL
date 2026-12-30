/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Rigid.LimitUniversal

/-!
# Functoriality of rigid limits

Isaksen, *Étale Realization on the A¹-Homotopy Theory of Schemes*,
Remark 5.11. Reindex a diagram and then map it to another rigid
diagram. The induced map of rigid limits commutes with the map of
ordinary limits.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace EtaleHomotopy

namespace RigidCoverDiagram.IsRigidLimit

variable {P : PointFamily.{u}} {J : Type v} [SmallCategory J]
  {U X : J ⥤ Scheme.{u}} {p : U ⟶ X}
  [HasLimit U] [HasLimit X] [IsLocallyNoetherian (limit X)]
  {a : RigidCoverDiagram P p} {W : Scheme.{u}} {r : W ⟶ limit X}
  {c : RigidCover P r} {g : W ⟶ limit U}

variable {K : Type w} [SmallCategory K] {V Y : K ⥤ Scheme.{u}} {q : V ⟶ Y}
  [HasLimit V] [HasLimit Y] [IsLocallyNoetherian (limit Y)]
  {b : RigidCoverDiagram P q} {W' : Scheme.{u}} {r' : W' ⟶ limit Y}
  {c' : RigidCover P r'} {g' : W' ⟶ limit V}

/-- A transformation from a reindexed rigid diagram induces a unique
rigid map over the induced morphism of the base limits. -/
theorem existsUnique_reindex (h : a.IsRigidLimit c g) (h' : b.IsRigidLimit c' g')
    (F : K ⥤ J) [HasLimit (F ⋙ U)] [HasLimit (F ⋙ X)]
    (f : F ⋙ X ⟶ Y) (u : F ⋙ U ⟶ V)
    (hu : ∀ j, (a.cover (F.obj j)).IsHom (b.cover j) (f.app j) (u.app j)) :
    ∃! t : W ⟶ W', c.IsHom c' (limit.pre X F ≫ limMap f) t ∧
      t ≫ g' = g ≫ limit.pre U F ≫ limMap u := by
  obtain ⟨t, ⟨ht, ht'⟩, _⟩ := h'.existsUnique_lift c (limit.pre X F ≫ limMap f)
    (fun j => (g ≫ limit.π U (F.obj j)) ≫ u.app j) (by
      intro j
      rw [Category.assoc, limMap_π, limit.pre_π_assoc]
      exact (h.proj (F.obj j)).comp (hu j))
  refine ⟨t, ⟨ht, ?_⟩, fun _ k => k.1.unique ht⟩
  apply limit.hom_ext
  intro j
  rw [Category.assoc, ht', Category.assoc, Category.assoc, Category.assoc, limMap_π,
    limit.pre_π_assoc]

end RigidCoverDiagram.IsRigidLimit

end EtaleHomotopy
