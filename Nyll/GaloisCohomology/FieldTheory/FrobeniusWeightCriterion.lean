/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.FieldTheory.FrobeniusWeights

/-! # Characterizing all monomial relations by Frobenius weights -/

public section

universe u

open Finset

namespace GaloisCohomology

variable {Ω : Type u} {Ω' ι : Type*} [Field Ω] [Field Ω'] [Fintype ι]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) Ω'] [Infinite Ω']
    [Algebra.IsAlgebraic (ZMod p) Ω']

open scoped Classical in
/-- A monomial is trivial precisely when every Frobenius component
represented among its factors is trivial. -/
theorem unit_prod_eq_one_iff_orbit_products (g : ι → Ω ≃+* Ω') (a : ι → ℤ) :
    (∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ a i) = 1) ↔
      ∀ (i : ι) (ζ : Ωˣ), (∏ j : {j // SameFrobeniusOrbit p (g j) (g i)},
        Units.map (g j).toRingHom.toMonoidHom ζ ^ a j) = 1 := by
  refine ⟨fun h i ↦ unit_prod_eq_one_on_frobenius_orbit p (g i) g a h, ?_⟩
  intro h ζ
  let S : Setoid ι := {
    r i j := SameFrobeniusOrbit p (g i) (g j)
    iseqv := by
      refine ⟨fun _ ↦ ⟨0, 0, fun _ ↦ rfl⟩, ?_, ?_⟩
      · rintro i j ⟨l, r, he⟩
        exact ⟨r, l, fun x ↦ (he x).symm⟩
      rintro i j k ⟨l, r, he⟩ ⟨u, v, he'⟩
      refine ⟨l + u, v + r, fun x ↦ ?_⟩
      rw [pow_add, pow_add, pow_mul, pow_mul, he, ← he', pow_right_comm] }
  let := Fintype.ofFinite (Quotient S)
  rw [← Finset.prod_fiberwise Finset.univ (Quotient.mk S)]
  apply Finset.prod_eq_one
  intro q _
  refine Quotient.inductionOn q ?_
  intro i
  have hq (j : ι) : j ∈ Finset.univ.filter (fun j ↦ Quotient.mk S j = Quotient.mk S i) ↔
      SameFrobeniusOrbit p (g j) (g i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.eq
  rw [Finset.prod_subtype _ hq]
  exact h i ζ

open scoped Classical in
/-- The integer relations among monomials of field isomorphisms are
exactly the vanishing weighted sums on the represented orbits. -/
theorem unit_prod_eq_one_iff_weights_vanish (g : ι → Ω ≃+* Ω') (a : ι → ℤ) :
    (∀ ζ : Ωˣ, (∏ i, Units.map (g i).toRingHom.toMonoidHom ζ ^ a i) = 1) ↔
      ∀ i, ∃ (m : ℕ) (r : ι → ℕ),
        (∀ j, SameFrobeniusOrbit p (g j) (g i) → ∀ x, g j x ^ p ^ m = g i x ^ p ^ r j) ∧
        (∑ j ∈ Finset.univ.filter (fun j ↦ SameFrobeniusOrbit p (g j) (g i)),
          (p : ℤ) ^ r j * a j) = 0 := by
  rw [unit_prod_eq_one_iff_orbit_products p]
  constructor
  · intro h i
    obtain ⟨m, r, hr⟩ := exists_orbit_weights p (g i) g 0
    simp only [Nat.zero_add] at hr
    refine ⟨m, r, hr, unit_exponent_eq p (g i) (fun ζ ↦ ?_)⟩
    rw [← frobenius_weighted_product p (g i) g m r hr a ζ, h i ζ, one_pow, zpow_zero]
  intro h i ζ
  obtain ⟨m, r, hr, hz⟩ := h i
  have he := frobenius_weighted_product p (g i) g m r hr a ζ
  rw [hz, zpow_zero] at he
  have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (ZMod p) Ω').injective p
  apply Units.ext
  apply iterateFrobenius_inj Ω' p m
  rw [Units.val_one, map_one, iterateFrobenius_def, ← Units.val_pow_eq_pow_val, he,
    Units.val_one]

end GaloisCohomology
