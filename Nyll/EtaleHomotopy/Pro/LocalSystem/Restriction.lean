/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Over

/-!
# Restricting a system over the base

Computing the cochains of a pulled-back coefficient system on a slice
is the same as restricting the original cochain functor by composition
of the structure maps.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {A : Type s} [Category.{v} A]

variable [HasProducts.{u} A] {S T : SSet.{u}} (L : LocalSystem S A)

/-- Pullbacks along triangles are unchanged by first pulling the system
back to the new base. -/
theorem pullAlong_pullback (a : T ⟶ S) {q : X ⟶ T} {r : Y ⟶ T}
    (f : X ⟶ Y) (h : f ≫ r = q) (e : f ≫ (r ≫ a) = q ≫ a) :
    (L.pullback a).pullAlong f h = L.pullAlong f e := by
  subst q
  rfl

/-- Restriction of the cochain functor to a slice computes cochains for
the restricted system. -/
theorem over_pullback (a : T ⟶ S) :
    (L.pullback a).over = (Over.map a).op ⋙ L.over := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun X Y f ↦ ?_
  exact heq_of_eq (L.pullAlong_pullback a f.unop.left (Over.w f.unop)
    (Over.w ((Over.map a).map f.unop)))

end EtaleHomotopy.LocalSystem
