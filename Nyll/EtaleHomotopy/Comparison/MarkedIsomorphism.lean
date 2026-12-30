/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Vertex

/-!
# Identifying local systems at a base vertex

Two pullbacks along pointed maps have a distinguished identification
of their base fibers. On a connected simplicial set at most one map
of local systems extends it.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace EtaleHomotopy.LocalSystem

variable {K Y : SSet.{u}} {D : Type w} [Category.{v} D]

variable {L M : LocalSystem Y D} {f g : K ⟶ Y}
  {x : K _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) (hg : g.app _ x = y)

/-- Preservation of the distinguished identification of the base fibers. -/
def IsMarkedIso (e : L.pullback f ≅ L.pullback g) : Prop :=
  e.hom.hom.app (op (K.elementsMk _ x)) ≫ (L.fiberPullbackIso g hg).hom =
    (L.fiberPullbackIso f hf).hom

theorem IsMarkedIso.unique [K.IsPreconnected] {a b : L.pullback f ≅ L.pullback g}
    (ha : IsMarkedIso hf hg a) (hb : IsMarkedIso hf hg b) : a = b := by
  apply Iso.ext
  exact hom_ext_of_vertex x ((cancel_mono (L.fiberPullbackIso g hg).hom).mp
    (ha.trans hb.symm))

/-- Change the model of the original local coefficient system. -/
def changeAlongIso (i : L ≅ M) (a : M.pullback f ≅ M.pullback g) :
    L.pullback f ≅ L.pullback g :=
  (pullbackFunctor D f).mapIso i ≪≫ a ≪≫ (pullbackFunctor D g).mapIso i.symm

theorem IsMarkedIso.changeAlongIso (i : L ≅ M) {a : M.pullback f ≅ M.pullback g}
    (ha : IsMarkedIso hf hg a) : IsMarkedIso hf hg (changeAlongIso i a) := by
  let p := op (K.elementsMk _ x)
  let q := op (Y.elementsMk _ y)
  change (((pullbackFunctor D f).map i.hom).hom.app p ≫ a.hom.hom.app p ≫
    ((pullbackFunctor D g).map i.inv).hom.app p) ≫ (L.fiberPullbackIso g hg).hom = _
  erw [Category.assoc, Category.assoc, fiberPullbackIso_naturality hg,
    ← Category.assoc (a.hom.hom.app p), show a.hom.hom.app p ≫ _ = _ from ha,
    ← Category.assoc, fiberPullbackIso_naturality hf, Category.assoc]
  exact (congrArg ((L.fiberPullbackIso f hf).hom ≫ ·)
    (((isLocalSystem Y D).ι.mapIso i).app q).hom_inv_id).trans (Category.comp_id _)

end EtaleHomotopy.LocalSystem
