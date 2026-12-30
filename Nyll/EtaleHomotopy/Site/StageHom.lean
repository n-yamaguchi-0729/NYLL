/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedHom
public import Nyll.EtaleHomotopy.Site.CoupleSpectralSequence

/-!
# Morphisms of iterated exact couples

Transport through the integer indexing is compatible with the
transition from one derived couple to the next.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

namespace Hom

open HomologicalComplex

noncomputable section

section

variable {r : ℤ} {B B' : ExactCouple.{u} r} (g : Hom B B')

/-- Transport a morphism along equalities of couples. -/
def cast {T T' : ExactCouple.{u} r} (e : B = T) (e' : B' = T') : Hom T T' :=
  e' ▸ e ▸ g

theorem derived_cast {T T' : ExactCouple.{u} r} (e : B = T) (e' : B' = T') :
    (g.cast e e').derived = g.derived.cast (congrArg _ e) (congrArg _ e') := by
  subst T T'
  rfl

/-- Reindex a morphism along an equality of page numbers. -/
def reindex {s : ℤ} (e : r = s) : Hom (e ▸ B) (e ▸ B') := by
  subst s
  exact g

theorem cast_comm {T T' : ExactCouple.{u} r} (e : B = T) (e' : B' = T') (x : Grade) :
    g.pageMap.f x ≫ eqToHom (congrArg (fun L ↦ L.E x) e') =
      eqToHom (congrArg (fun L ↦ L.E x) e) ≫ (g.cast e e').pageMap.f x := by
  subst T T'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
  rfl

end

variable {C C' : ExactCouple.{u} 1} (f : Hom C C')

/-- Induced morphism after a prescribed number of derived couples. -/
def iterate : ∀ t : ℕ, Hom (C.iterate t) (C'.iterate t)
  | 0 => f
  | t + 1 => (iterate t).derived

/-- Induced morphism at a specified page number. -/
def stage (r : ℤ) (h : 1 ≤ r) : Hom (C.stage r h) (C'.stage r h) :=
  (f.iterate (r - 1).toNat).reindex (by omega)

theorem stage_nat (t : ℕ) (h : 1 ≤ (t : ℤ) + 1) :
    f.stage ((t : ℤ) + 1) h =
      (f.iterate t).cast (C.stage_nat t h).symm (C'.stage_nat t h).symm := by
  have aux (n : ℕ) (e : n = t) (he : (n : ℤ) + 1 = (t : ℤ) + 1)
      (h₁ : C.iterate t = he ▸ C.iterate n) (h₂ : C'.iterate t = he ▸ C'.iterate n) :
      (f.iterate n).reindex he = (f.iterate t).cast h₁ h₂ := by
    subst n
    rfl
  exact aux ((t : ℤ) + 1 - 1).toNat (by omega) (by omega) _ _

theorem stage_succ (r : ℤ) (h : 1 ≤ r) :
    f.stage (r + 1) (by omega) =
      (f.stage r h).derived.cast (C.stage_succ r h).symm (C'.stage_succ r h).symm := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = (t : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
  refine (f.stage_nat (t + 1) (by omega)).trans ?_
  rw [stage_nat, derived_cast]
  have aux {s : ℤ} {A A' B B' D D' : ExactCouple.{u} s} (g : Hom A A')
      (e : A = B) (e' : A' = B') (h₁ : B = D) (h₂ : B' = D') :
      g.cast (e.trans h₁) (e'.trans h₂) = (g.cast e e').cast h₁ h₂ := by
    subst B B' D D'
    rfl
  exact aux _ _ _ _ _

end

end Hom

end ExactCouple

end EtaleHomotopy
