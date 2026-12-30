/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeCocycle
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Map

/-!
# Monodromy of an edge cocycle

The cocycle identity is precisely the relation required to extend
transport along edges to a functor from the fundamental groupoid.
Restriction to loops at a chosen vertex gives a representation,
naturally in the pointed simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet.FundamentalGroupoid
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X Y : SSet.{u}} (c : EdgeCocycle G X)

/-- The triangle identity in terms of edges with given endpoints. -/
theorem triangle {x y z : X _⦋0⦌} {e : X.Edge x y} {f : X.Edge y z}
    {g : X.Edge x z} (h : e.CompStruct f g) : c.c f.edge * c.c e.edge = c.c g.edge := by
  rw [← h.d₂, ← h.d₀, ← h.d₁]
  exact (c.cocycle _).symm

/-- Extend edge transport to the fundamental groupoid. -/
def monodromy : X.FundamentalGroupoid ⥤ SingleObj G :=
  SSet.FundamentalGroupoid.desc (fun _ ↦ SingleObj.star G)
    (fun e ↦ c.c e.edge) (fun h ↦ c.triangle h)

/-- On an edge, monodromy is the given transport element. -/
theorem monodromy_homMk {x y : X _⦋0⦌} (e : X.Edge x y) :
    c.monodromy.map (homMk e) = c.c e.edge :=
  desc_map_homMk (fun _ ↦ SingleObj.star G) (fun e ↦ c.c e.edge) (fun h ↦ c.triangle h) e

private theorem map_edge (F : X.FundamentalGroupoid ⥤ SingleObj G)
    {x y : X _⦋0⦌} (e : X.Edge x y) :
    (F.map (homMk (SSet.Edge.mk' e.edge)) : G) = F.map (homMk e) := by
  generalize he : e.edge = b
  have hx := e.src_eq
  have hy := e.tgt_eq
  rw [he] at hx hy
  subst x y
  rw [show e = SSet.Edge.mk' b from SSet.Edge.ext he]

/-- Edge transport obtained by restricting a functor to the generating edges. -/
def ofMonodromy (F : X.FundamentalGroupoid ⥤ SingleObj G) : EdgeCocycle G X where
  c e := F.map (homMk (SSet.Edge.mk' e))
  cocycle t := by
    obtain ⟨_, _, _, e, f, g, h, rfl⟩ := SSet.Edge.CompStruct.exists_of_simplex t
    rw [h.d₁, h.d₀, h.d₂, map_edge, map_edge, map_edge, ← h.homMk_comp]
    exact F.map_comp _ _

/-- All transport around paths can be recovered from the edge values. -/
theorem monodromy_ofMonodromy (F : X.FundamentalGroupoid ⥤ SingleObj G) :
    (ofMonodromy F).monodromy = F := by
  refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  erw [eqToHom_refl, Category.id_comp, Category.comp_id, monodromy_homMk]
  exact map_edge F e

/-- The representation on loops based at a distinguished vertex. -/
def representation (x : X _⦋0⦌) : fundamentalGroup x →* G :=
  (SingleObj.mapHom _ _).symm (includeBaseVertex x ⋙ c.monodromy)

/-- The representation evaluates loops by the transport functor. -/
theorem representation_apply (x : X _⦋0⦌) (γ : fundamentalGroup x) :
    c.representation x γ = c.monodromy.map γ.asIso.hom := rfl

/-- Monodromy commutes with restriction of cocycles. -/
theorem monodromy_pullback (f : Y ⟶ X) :
    (c.pullback f).monodromy = SSet.mapFundamentalGroupoid f ⋙ c.monodromy := by
  refine SSet.FundamentalGroupoid.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  erw [eqToHom_refl, Category.id_comp, Category.comp_id, monodromy_homMk,
    Functor.comp_map, SSet.mapFundamentalGroupoid_map_homMk, monodromy_homMk]
  rfl

/-- Pullback of cocycles acts on representations by precomposition. -/
theorem representation_pullback (f : Y ⟶ X) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (h : f.app _ y = x) :
    (c.pullback f).representation y = (c.representation x).comp (mapFundamentalGroup f h) := by
  subst x
  apply MonoidHom.ext
  intro γ
  rw [representation_apply, monodromy_pullback]
  rfl

end EtaleHomotopy.EdgeCocycle
