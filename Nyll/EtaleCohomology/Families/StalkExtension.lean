/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksCore.CategoryTheory.Abelian.DeltaFunctor.Effaceable

/-!
# Equivariant comparison of universal δ-functors

A natural isomorphism in degree zero between two universal δ-functors
extends in all degrees, respecting any pair of actions which commute
with connecting homomorphisms and agree in degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace EtaleCohomology.Families

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (F G : DeltaFunctor C D) [F.IsUniversal] [G.IsUniversal]
    (e : F.functor 0 ≅ G.functor 0)

/-- The natural comparison in degree `n` induced by the initial isomorphism. -/
def stalkExtension (n : ℕ) : F.functor n ≅ G.functor n :=
  let a := DeltaFunctor.IsUniversal.isoOfIso e
  { hom := a.hom.app n
    inv := a.inv.app n
    hom_inv_id := congrArg (fun t => t.app n) a.hom_inv_id
    inv_hom_id := congrArg (fun t => t.app n) a.inv_hom_id }

/-- Two endomorphisms agreeing on the initial component are intertwined
by the extension in every degree. -/
theorem stalkExtension_action (a : F ⟶ F) (b : G ⟶ G)
    (hab : a.app 0 ≫ e.hom = e.hom ≫ b.app 0) (n : ℕ) :
    a.app n ≫ (stalkExtension F G e n).hom = (stalkExtension F G e n).hom ≫ b.app n := by
  let L := DeltaFunctor.IsUniversal.isoOfIso e
  have h : a ≫ L.hom = L.hom ≫ b := by
    apply DeltaFunctor.IsUniversal.hom_ext_zero
    change a.app 0 ≫ L.hom.app 0 = L.hom.app 0 ≫ b.app 0
    rw [show L.hom.app 0 = e.hom from DeltaFunctor.IsUniversal.isoOfIso_hom_app_zero e]
    exact hab
  exact congrArg (fun t => t.app n) h

end EtaleCohomology.Families
