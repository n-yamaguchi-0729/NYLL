/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.FiltrationMap

/-!
# Naturality of spectral sequence convergence

The comparison with each stable page is compatible with the map on
the corresponding graded quotient of the abutment.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

namespace ExactCouple

namespace Hom

open HomologicalComplex

noncomputable section

variable {C C' : ExactCouple.{u} 1} (f : Hom C C')

theorem page_reindex (r : ℤ) (hr : 1 ≤ r) (t : ℕ) (ht : r = t + (1 : ℤ))
    (x y : Grade) (e : x = y)
    (e₁ : (C.iterate t).E x = (C.spectralSequence.page r hr).X y)
    (e₂ : (C'.iterate t).E x = (C'.spectralSequence.page r hr).X y) :
    eqToHom e₁ ≫ (f.spectralMap.hom r hr).f y =
      (f.iterate t).pageMap.f x ≫ eqToHom e₂ := by
  subst r y
  change eqToHom e₁ ≫ (f.stage _ _).pageMap.f x = _
  rw [stage_nat]
  exact ((f.iterate t).cast_comm (C.stage_nat t hr).symm (C'.stage_nat t hr).symm x).symm

/-- The square relating comparison with the abutment and maps of
spectral sequences on a stable page commutes. -/
theorem comm_convergence (h : C.FirstQuadrant) (h' : C'.FirstQuadrant)
    (p q : ℕ) (r : ℤ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 1 < r) :
    (h.convergence p q r hp hq).hom ≫ (f.spectralMap.hom r (by omega)).f (p, q) =
      AddCommGrpCat.ofHom (f.gradedMap (p + q) p) ≫ (h'.convergence p q r hp hq).hom := by
  let t := (r - 1).toNat
  have he : diagonal (p + q) p = ((p : ℤ), (q : ℤ)) := by
    ext <;> simp only [diagonal, Nat.cast_add]
    omega
  have H (L : ExactCouple.{u} 1) :
      (L.iterate t).E (diagonal (p + q) p) =
        (L.spectralSequence.page r (by omega)).X (p, q) := by
    have aux (s : ℤ) (hs : 1 ≤ s) (e : s = (t : ℤ) + 1) :
        (L.spectralSequence.page s hs).X (p, q) = (L.iterate t).E (diagonal (p + q) p) := by
      subst s
      rw [page_nat, he]
    rw [aux _ _ (by omega)]
  change (AddCommGrpCat.ofHom (h.gradedMap (p + q) p t (by omega)) ≫ eqToHom (H C)) ≫ _ =
    _ ≫ AddCommGrpCat.ofHom (h'.gradedMap (p + q) p t (by omega)) ≫ eqToHom (H C')
  rw [Category.assoc, f.page_reindex r _ t (by omega) _ _ he (H C) (H C'),
    ← Category.assoc, ← Category.assoc]
  congr 1
  apply ConcreteCategory.hom_ext
  exact f.comm_gradedMap h h' _ _ _ _

end

end Hom

end ExactCouple

end EtaleHomotopy
