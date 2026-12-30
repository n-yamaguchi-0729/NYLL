/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Paths
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.FundamentalGroup

/-!
# The realization unit on fundamental groupoids

Use the comparison on components for existence of paths, and the
comparison at each base vertex for the bijection on all path sets.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A bijection on components and isomorphisms at all base vertices
give an equivalence of fundamental groupoids. -/
theorem isEquivalence_of_bijective_π₀_π₁ {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : Function.Bijective (SSet.mapπ₀ f))
    (k : ∀ x : X _⦋0⦌, Function.Bijective (mapFundamentalGroup f (x := x) rfl)) :
    (SSet.mapFundamentalGroupoid f).IsEquivalence := by
  let F := SSet.mapFundamentalGroupoid f
  have hb (x y : X.FundamentalGroupoid) :
      Function.Bijective (F.map : (x ⟶ y) → (F.obj x ⟶ F.obj y)) := by
    obtain ⟨v, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective x
    exact bijective_paths_of_aut F _ _ (k v) (EdgeCocycle.reflect_paths f h.injective v y)
  refine ⟨⟨fun {x y} ↦ (hb x y).injective⟩, ⟨fun {x y} ↦ (hb x y).surjective⟩, ⟨?_⟩⟩
  intro y
  obtain ⟨v, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective y
  obtain ⟨z, hz⟩ := h.surjective (SSet.π₀.mk v)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective z
  exact ⟨SSet.FundamentalGroupoid.mk x,
    nonempty_iso_of_π₀_eq (x := f.app _ x) (y := v) hz⟩

/-- Realization followed by the singular complex preserves the full fundamental groupoid. -/
theorem isEquivalence_realizationUnit (X : SSet.{u}) :
    (SSet.mapFundamentalGroupoid (sSetTopAdj.unit.app X)).IsEquivalence :=
  isEquivalence_of_bijective_π₀_π₁ _
    ((CategoryTheory.isIso_iff_bijective
      (SSet.π₀Functor.map (sSetTopAdj.unit.app X))).mp inferInstance)
    (fun _ ↦ bijective_mapFundamentalGroup_realizationUnit X rfl)

end EtaleHomotopy
