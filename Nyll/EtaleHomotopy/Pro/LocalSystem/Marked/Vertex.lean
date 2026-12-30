/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pullback

/-!
# Evaluation at a distinguished vertex

On a preconnected simplicial set, a morphism of local systems is
determined at one vertex. The identification of the fiber of a
pullback with the original fiber is natural in the system.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v w

namespace EtaleHomotopy.LocalSystem

variable {K Y : SSet.{u}} {D : Type w} [Category.{v} D]

/-- Evaluation at one vertex is faithful on a connected simplicial set. -/
theorem hom_ext_of_vertex [K.IsPreconnected] {L M : LocalSystem K D}
    (x : K _⦋0⦌) {f g : L ⟶ M}
    (h : f.hom.app (op (K.elementsMk _ x)) = g.hom.app (op (K.elementsMk _ x))) :
    f = g := by
  apply (fullyFaithfulMonodromy K D).map_injective
  refine NatTrans.ext (funext fun y ↦ ?_)
  obtain ⟨z, rfl⟩ := SSet.FundamentalGroupoid.mk_surjective y
  obtain ⟨e⟩ := nonempty_iso_of_π₀_eq (Subsingleton.elim (SSet.π₀.mk x) (SSet.π₀.mk z))
  have k : (monodromyMap f).app (SSet.FundamentalGroupoid.mk x) =
      (monodromyMap g).app (SSet.FundamentalGroupoid.mk x) := h
  apply (cancel_epi (L.monodromy.map e.hom)).mp
  exact ((monodromyMap f).naturality e.hom).trans
    ((congrArg (· ≫ M.monodromy.map e.hom) k).trans ((monodromyMap g).naturality e.hom).symm)

variable {L M : LocalSystem Y D} {f : K ⟶ Y}
  {x : K _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y)

/-- A map of systems respects the identification of a pulled-back fiber. -/
@[reassoc]
theorem fiberPullbackIso_naturality (a : L ⟶ M) :
    ((pullbackFunctor D f).map a).hom.app (op (K.elementsMk _ x)) ≫
        (M.fiberPullbackIso f hf).hom =
      (L.fiberPullbackIso f hf).hom ≫ a.hom.app (op (Y.elementsMk _ y)) := by
  subst y
  exact (Category.comp_id (a.hom.app (op (Y.elementsMk _ (f.app _ x))))).trans
    (Category.id_comp _).symm

end EtaleHomotopy.LocalSystem
