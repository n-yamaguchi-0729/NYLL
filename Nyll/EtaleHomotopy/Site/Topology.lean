/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.BaseChange

/-!
# The étale topology of a diagram of schemes

A sieve covers if it contains a jointly surjective family of arrows within
the degree of its target. Pullback stability must allow arbitrary changes
of degree. In the simplicial case this gives the site of Friedlander, *Étale Homotopy of Simplicial
Schemes*, Definition 1.4.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open CategoryTheory.Limits

variable {X : J ⥤ Scheme.{u}} {U V : EtaleOpen X}

/-- Every point lifts along a vertical arrow in the sieve. -/
def IsEtaleCovering (R : Sieve U) : Prop :=
  ∀ x : U.left, ∃ (A : (X.obj U.level).Etale) (g : A ⟶ U.obj),
    R ((levelInclusion X U.level).map g) ∧ x ∈ Set.range g.left

/-- A covering remains covering after an arbitrary change of level. -/
theorem IsEtaleCovering.pullback {R : Sieve U} (hR : IsEtaleCovering R) (f : V ⟶ U) :
    IsEtaleCovering (R.pullback f) := by
  intro x
  obtain ⟨A, g, hg, y, hy⟩ := hR (f.left x)
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := f.left) (g := g.left)
    x y hy.symm
  refine ⟨EtaleOpen.baseChange f g, EtaleOpen.baseChangeFst f g, ?_, z, hz⟩
  change R ((levelInclusion X V.level).map (EtaleOpen.baseChangeFst f g) ≫ f)
  rw [(EtaleOpen.isPullback_baseChange f g).w]
  exact R.downward_closed hg _

/-- The Grothendieck topology of the étale site of a diagram of schemes. -/
def etaleTopology (X : J ⥤ Scheme.{u}) : GrothendieckTopology (EtaleOpen X) where
  sieves _ := {R | IsEtaleCovering R}
  top_mem' U x := ⟨U.obj, 𝟙 U.obj, trivial, x, rfl⟩
  pullback_stable' _ _ _ f h := IsEtaleCovering.pullback h f
  transitive' U _ hS R hR x := by
    obtain ⟨A, g, hg, y, hy⟩ := hS x
    obtain ⟨B, f, hf, z, hz⟩ := hR hg y
    refine ⟨B, f ≫ g, ?_, z, ?_⟩
    · rw [Functor.map_comp]
      exact hf
    · change (f.left ≫ g.left) z = x
      rw [Scheme.Hom.comp_apply, hz, hy]

/-- The covering criterion for a sieve on a vertical étale open. -/
theorem mem_etaleTopology_iff (R : Sieve U) :
    R ∈ etaleTopology X U ↔ ∀ x : U.left,
      ∃ (A : (X.obj U.level).Etale) (g : A ⟶ U.obj),
        R ((levelInclusion X U.level).map g) ∧ x ∈ Set.range g.left := Iff.rfl

end EtaleHomotopy
