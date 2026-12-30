/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Edges
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic
public import Mathlib.CategoryTheory.Core

/-!
# The monodromy of a simplicial local system

Transport on vertices and edges defines a functor out of the fundamental
groupoid without any Kan condition. Compare Friedlander, *Étale Homotopy
of Simplicial Schemes*, p. 48.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable (L : LocalSystem X A) {x y : X _⦋0⦌}

/-- The functor of transport isomorphisms on the fundamental groupoid. -/
noncomputable def monodromyCore : X.FundamentalGroupoid ⥤ Core A :=
  SSet.FundamentalGroupoid.desc (fun x ↦ ⟨L.fiber x⟩) (fun e ↦ ⟨L.along e⟩)
    (fun h ↦ Core.hom_ext (L.along_comp h))

/-- The monodromy of a local coefficient system. -/
noncomputable def monodromy : X.FundamentalGroupoid ⥤ A :=
  L.monodromyCore ⋙ Core.inclusion A

/-- On a vertex one recovers its fiber. -/
theorem monodromy_obj (x : X _⦋0⦌) :
    L.monodromy.obj (.mk x) = L.fiber x := rfl

/-- The monodromy along an edge is the prescribed transport. -/
theorem monodromy_homMk (e : X.Edge x y) :
    L.monodromy.map (SSet.FundamentalGroupoid.homMk e) = (L.along e).hom := by
  unfold monodromy monodromyCore
  rw [Functor.comp_map, SSet.FundamentalGroupoid.desc_map_homMk]
  · rfl
  · exact fun h ↦ Core.hom_ext (L.along_comp h)

variable {L M : LocalSystem X A}

/-- A change of local coefficients intertwines transport along edges. -/
theorem along_naturality (φ : L ⟶ M) (e : X.Edge x y) :
    (L.along e).hom ≫ φ.hom.app (op (X.elementsMk _ y)) =
      φ.hom.app (op (X.elementsMk _ x)) ≫ (M.along e).hom := by
  have : IsIso (M.transport (SimplexCategory.δ 0) e.tgt_eq) :=
    (M.transportIso (SimplexCategory.δ 0) e.tgt_eq).isIso_hom
  apply (cancel_mono (M.transport (SimplexCategory.δ 0) e.tgt_eq)).mp
  erw [Category.assoc (L.along e).hom, Category.assoc _ (M.along e).hom,
    ← transport_naturality φ _ e.tgt_eq, along_hom_transport_assoc, along_hom_transport,
    transport_naturality]
  rfl

/-- A morphism of local systems induces a natural transformation of monodromies. -/
noncomputable def monodromyMap (φ : L ⟶ M) : L.monodromy ⟶ M.monodromy :=
  SSet.FundamentalGroupoid.natTransMk (fun x ↦ φ.hom.app (op (X.elementsMk _ x)))
    (fun {_ _} e ↦ by
      erw [monodromy_homMk, monodromy_homMk]
      exact along_naturality φ e)

/-- Monodromy as a functor of the local coefficient system. -/
noncomputable def monodromyFunctor (X : SSet.{u}) (A : Type s) [Category.{v} A] :
    LocalSystem X A ⥤ (X.FundamentalGroupoid ⥤ A) where
  obj := monodromy
  map := monodromyMap
  map_id _ := rfl
  map_comp _ _ := rfl

end EtaleHomotopy.LocalSystem
