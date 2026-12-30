/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Equations

/-!
# Combining absolute equations on the line

Over the rational function field the different equations are coprime,
so the product remains separable. This gives one splitting field for
all of the equations.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

universe u

variable {K : Type u} [Field K]

variable {s : Finset K[X][X]}

/-- The product of a finite set of test equations is generically separable. -/
theorem separable_product_of_test (hs : ∀ p ∈ s, IsTestEquation p) :
    ((∏ p ∈ s, p).map (algebraMap K[X] (FractionRing K[X]))).Separable := by
  let j := algebraMap K[X] (FractionRing K[X])
  have hi (p) (hp : p ∈ s) : Irreducible (p.map j) :=
    (hs p hp).monic.irreducible_iff_irreducible_map_fraction_map.mp (hs p hp).irreducible
  rw [Polynomial.map_prod]
  apply Polynomial.separable_prod'
  · intro p hp q hq hn
    apply (hi p hp).coprime_iff_not_dvd.mpr
    intro hd
    have he := eq_of_monic_of_associated ((hs p hp).monic.map j) ((hs q hq).monic.map j)
      ((hi p hp).associated_of_dvd (hi q hq) hd)
    exact hn (Polynomial.map_injective j (IsFractionRing.injective _ _) he)
  · exact fun p hp => (generic_separable_iff_derivative_ne_zero _ (hs p hp).monic
      (hs p hp).irreducible).mpr (hs p hp).derivative_ne

/-- Irreducibility of every finite family of test equations at a
common parameter is sufficient for Hilbertianity. -/
theorem isHilbertian_of_test_equations (h : ∀ s : Finset K[X][X],
    (∀ p ∈ s, IsTestEquation p) → ∃ a : K, ∀ p ∈ s, Irreducible (p.map (evalRingHom a))) :
    IsHilbertian K := by
  classical
  apply isHilbertian_iff_absolute_avoidance.mpr
  intro s hs
  let i := (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv.toRingHom
  obtain ⟨a, ha⟩ := h (s.image fun p => p.map i) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact isTestEquation_of_absolute (hs p hp))
  let x : Unit → K := fun _ => a
  refine ⟨x, fun p hp b => ?_⟩
  have he := ha (p.map i) (Finset.mem_image_of_mem _ hp)
  rw [Polynomial.map_map, show (evalRingHom a).comp i =
    MvPolynomial.eval x from evalRingHom_comp_uniqueAlgEquiv x] at he
  rw [eval₂_eq_eval_map]
  apply eval_ne_zero_of_irreducible he
  rw [(hs p hp).monic.natDegree_map]
  have := (hs p hp).degree
  omega

end HilbertianFields.Haran
