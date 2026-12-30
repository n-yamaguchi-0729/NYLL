/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.ComponentColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Exactness for finite disjoint unions of filtered categories

In an abelian category satisfying AB5, the induced map on colimits
is monic for a pointwise monic map whenever the indexing category
decomposes into finitely many filtered parts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace EtaleHomotopy

namespace Labeling

variable {J : Type u} [Category.{v} J] {I : Type w} [Finite I]
  {C : Type*} [Category* C] [Abelian C]
  [HasColimitsOfSize.{v, u} C] [AB5OfSize.{v, u} C]

/-- A finite coproduct of filtered colimits preserves monomorphisms. -/
theorem mono_colimMap (d : Labeling J I)
    [∀ i, IsFiltered (d.part i).FullSubcategory] {F G : J ⥤ C}
    (f : F ⟶ G) [Mono f] : Mono (colimMap f) := by
  have h (i : I) : Mono (colimMap (Functor.whiskerLeft (d.part i).ι f)) := by
    have : Mono (Functor.whiskerLeft (d.part i).ι f) := by
      rw [NatTrans.mono_iff_mono_app]
      intro j
      exact (NatTrans.mono_iff_mono_app f).mp inferInstance j.obj
    exact inferInstanceAs (Mono (colim.map (Functor.whiskerLeft (d.part i).ι f)))
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have : Mono (Limits.Sigma.map (fun i ↦ colimMap (Functor.whiskerLeft (d.part i).ι f))) :=
    Sigma.map_mono _
  exact mono_of_mono_fac (d.iso_naturality F f)

end Labeling

end EtaleHomotopy
