/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.CouplePage

/-!
# Morphisms of exact couples

A morphism commuting with all three maps induces a chain map
between the associated pages.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

variable {r : ℤ} {C C' : ExactCouple.{u} r}

/-- A homogeneous morphism of bidegree zero between exact couples. -/
structure Hom (C C' : ExactCouple.{u} r) where
  /-- Action on internal groups. -/
  D : ∀ x, C.D x →+ C'.D x
  /-- Action on page groups. -/
  E : ∀ x, C.E x →+ C'.E x
  /-- Compatibility with internal maps. -/
  comm_i : ∀ {x y} (h : lower x = y) (a : C.D x), D y (C.i h a) = C'.i h (D x a)
  /-- Compatibility with the map to the page. -/
  comm_j : ∀ x (a : C.D x), E x (C.j x a) = C'.j x (D x a)
  /-- Compatibility with the map from the page. -/
  comm_k : ∀ {x y} (h : next r x = y) (a : C.E x), D y (C.k h a) = C'.k h (E x a)

namespace Hom

noncomputable section

variable (f : Hom C C')

/-- A morphism of couples commutes with the page differential. -/
theorem comm_δ {x y} (h : next r x = y) (a : C.E x) :
    f.E y (C.δ h a) = C'.δ h (f.E x a) := by
  rw [δ, δ, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, f.comm_j, f.comm_k]

/-- The induced map of complexes on the page of the exact couple. -/
def pageMap : C.page ⟶ C'.page where
  f x := AddCommGrpCat.ofHom (f.E x)
  comm' x y h := by
    rw [page_d _ h, page_d _ h]
    apply ConcreteCategory.hom_ext
    exact fun a ↦ (f.comm_δ h a).symm

end

end Hom

end ExactCouple

end EtaleHomotopy
