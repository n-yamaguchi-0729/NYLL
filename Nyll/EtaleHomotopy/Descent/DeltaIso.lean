/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksCore.CategoryTheory.Abelian.DeltaFunctor.Effaceable

/-!
# Isomorphisms of cohomological δ-functors

If a given morphism between universal δ-functors is invertible in degree
zero, choose an inverse while keeping the original morphism in all degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace EtaleHomotopy.Resolution

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  {D E : DeltaFunctor A B}

/-- The natural isomorphism in degree `n` of an isomorphism of δ-functors. -/
def deltaIsoApp (e : D ≅ E) (n : ℕ) : D.functor n ≅ E.functor n where
  hom := e.hom.app n
  inv := e.inv.app n
  hom_inv_id := congrArg (fun a ↦ a.app n) e.hom_inv_id
  inv_hom_id := congrArg (fun a ↦ a.app n) e.inv_hom_id

/-- An isomorphism of universal δ-functors with a prescribed forward map. -/
def deltaIsoOfMap [D.IsUniversal] [E.IsUniversal] (a : D ⟶ E) [IsIso (a.app 0)] :
    D ≅ E where
  hom := a
  inv := DeltaFunctor.IsUniversal.lift E (inv (a.app 0))
  hom_inv_id := by
    apply DeltaFunctor.IsUniversal.hom_ext_zero
    rw [DeltaFunctor.comp_app, DeltaFunctor.IsUniversal.lift_app_zero,
      IsIso.hom_inv_id, DeltaFunctor.id_app]
  inv_hom_id := by
    apply DeltaFunctor.IsUniversal.hom_ext_zero
    rw [DeltaFunctor.comp_app, DeltaFunctor.IsUniversal.lift_app_zero,
      IsIso.inv_hom_id, DeltaFunctor.id_app]

end EtaleHomotopy.Resolution
