/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.QuadraticFamily
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Hilbertian fields are not separably closed

The quadratic family `X² + X - T` gives an irreducible separable
quadratic even in characteristic two.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K : Type*} [Field K]

/-- A Hilbertian field cannot be separably closed. -/
theorem IsHilbertian.not_isSepClosed (hK : IsHilbertian K) : ¬ IsSepClosed K := by
  classical
  intro h
  let f := quadraticFamily (MvPolynomial.X (R := K) ())
  have hi := quadraticFamily_irreducible K Unit ()
  obtain ⟨a, _, ha⟩ := hK Unit {f} 1 one_ne_zero (by
    intro p hp
    rw [Finset.mem_singleton] at hp
    subst p
    unfold f
    refine ⟨hi, ?_⟩
    rw [quadraticFamily_map] at hi ⊢
    exact quadraticFamily_separable hi)
  have hr := ha f (Finset.mem_singleton_self _)
  unfold f at hr
  rw [quadraticFamily_map, MvPolynomial.eval_X] at hr
  have hd := (IsSepClosed.splits_of_separable _ (quadraticFamily_separable hr))
    |>.natDegree_eq_one_of_irreducible hr
  rw [quadraticFamily_natDegree] at hd
  exact (show (2 : ℕ) ≠ 1 by decide) hd

end HilbertianFields
