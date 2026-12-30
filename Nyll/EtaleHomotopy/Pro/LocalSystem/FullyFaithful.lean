/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.ExtendVertex

/-!
# Full faithfulness of monodromy

A map of local systems is determined by its components at vertices.
A family of maps at the vertices extends uniquely to all simplices
if it intertwines edge transport.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{v} A]

variable {L M : LocalSystem X A}

/-- Turn a natural transformation of monodromies into a map of local systems. -/
noncomputable def ofMonodromyMap (φ : L.monodromy ⟶ M.monodromy) : L ⟶ M :=
  ObjectProperty.homMk
    { app := fun x ↦ extendVertex φ x.unop.val
      naturality := fun {_ _} a ↦ extendVertex_naturality φ a.unop.hom.unop a.unop.map_val }

/-- Extension of a transformation recovers the given monodromy map. -/
theorem monodromyMap_ofMonodromyMap (φ : L.monodromy ⟶ M.monodromy) :
    monodromyMap (ofMonodromyMap φ) = φ := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  obtain ⟨p, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective x
  exact extendVertex_vertex φ p

/-- A morphism of local systems is recovered by extension from vertices. -/
theorem ofMonodromyMap_monodromyMap (φ : L ⟶ M) :
    ofMonodromyMap (monodromyMap φ) = φ := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun x ↦ ?_))
  let a := SimplexCategory.const ⦋0⦌ x.unop.obj.unop 0
  apply (cancel_epi (L.transportIso a (y := x.unop.val) rfl).hom).mp
  exact (extendVertex_initial (monodromyMap φ) x.unop.val).trans
    (transport_naturality φ a (y := x.unop.val) rfl).symm

/-- Monodromy embeds the category of local systems fully faithfully
into the functor category of the fundamental groupoid. -/
noncomputable def fullyFaithfulMonodromy (X : SSet.{u}) (A : Type s) [Category.{v} A] :
    (monodromyFunctor X A).FullyFaithful where
  preimage := ofMonodromyMap
  map_preimage := monodromyMap_ofMonodromyMap
  preimage_map := ofMonodromyMap_monodromyMap

end EtaleHomotopy.LocalSystem
