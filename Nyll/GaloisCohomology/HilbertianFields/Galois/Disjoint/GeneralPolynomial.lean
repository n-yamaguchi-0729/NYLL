/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# The general monic polynomial

We use the coefficient of the term of degree `n - i - 1` as the parameter
indexed by `i`. Substitution of the elementary symmetric polynomials thus
gives the product of the factors `X + Xᵢ`.
-/

@[expose] public section

namespace HilbertianFields.Symmetric

open Polynomial

variable {R S ι : Type*} [CommRing R] [CommRing S]

/-- The general monic polynomial of degree `n` over `R`. -/
noncomputable def generalPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    Polynomial (MvPolynomial (Fin n) R) :=
  X ^ n + ∑ i : Fin n, C (MvPolynomial.X i) * X ^ (n - (i.val + 1))

/-- Extending the constants simply changes the coefficient ring. -/
theorem map_generalPolynomial (f : R →+* S) (n : ℕ) :
    (generalPolynomial R n).map (MvPolynomial.map f) = generalPolynomial S n := by
  simp only [generalPolynomial, Polynomial.map_add, Polynomial.map_pow, map_X,
    Polynomial.map_sum, Polynomial.map_mul, map_C, MvPolynomial.map_X]

variable [Fintype ι]

/-- Vieta's formula with the independent coefficient variables replaced by
the elementary symmetric functions. -/
theorem map_generalPolynomial_of_esymm
    (φ : MvPolynomial (Fin (Fintype.card ι)) R →+* MvPolynomial ι R)
    (hφ : ∀ i, φ (MvPolynomial.X i) = MvPolynomial.esymm ι R (i.val + 1)) :
    (generalPolynomial R (Fintype.card ι)).map φ =
      ∏ i : ι, (X + C (MvPolynomial.X i)) := by
  rw [MvPolynomial.prod_C_add_X_eq_sum_esymm, Finset.sum_range_succ', add_comm,
    ← Fin.sum_univ_eq_sum_range]
  simp only [generalPolynomial, Polynomial.map_add, Polynomial.map_pow, map_X,
    Polynomial.map_sum, Polynomial.map_mul, map_C, hφ, MvPolynomial.esymm_zero,
    map_one, one_mul, Nat.sub_zero]

/-- The elementary symmetric functions identify the coefficient ring with
the invariant subring. Here we regard the embedding as taking values in
the full polynomial ring. -/
noncomputable def vietaMap (ι R : Type*) [Fintype ι] [CommRing R] :
    MvPolynomial (Fin (Fintype.card ι)) R →+* MvPolynomial ι R :=
  (algebraMap (MvPolynomial.symmetricSubalgebra ι R) (MvPolynomial ι R)).comp
    (MvPolynomial.esymmAlgEquiv ι R rfl).toRingEquiv.toRingHom

/-- The coefficient parameters embed by algebraic independence. -/
theorem vietaMap_injective (ι R : Type*) [Fintype ι] [CommRing R] :
    Function.Injective (vietaMap ι R) :=
  Subtype.val_injective.comp (MvPolynomial.esymmAlgEquiv ι R rfl).injective

/-- The factorization of the general monic polynomial over the ring of roots. -/
theorem map_vietaMap_generalPolynomial (ι R : Type*) [Fintype ι] [CommRing R] :
    (generalPolynomial R (Fintype.card ι)).map (vietaMap ι R) =
      ∏ i : ι, (X + C (MvPolynomial.X i)) := by
  apply map_generalPolynomial_of_esymm
  intro i
  change ((MvPolynomial.esymmAlgEquiv ι R rfl) (MvPolynomial.X i)).val = _
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]

/-- The leading coefficient is one, including in degree zero. -/
theorem monic_generalPolynomial (R : Type*) [CommRing R] (n : ℕ) :
    (generalPolynomial R n).Monic := by
  suffices (generalPolynomial R (Fintype.card (Fin n))).Monic by
    rwa [Fintype.card_fin] at this
  rw [(vietaMap_injective (Fin n) R).monic_map_iff, map_vietaMap_generalPolynomial]
  exact monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

/-- The degree is the number of independent parameters. -/
theorem natDegree_generalPolynomial (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (generalPolynomial R n).natDegree = n := by
  suffices (generalPolynomial R (Fintype.card (Fin n))).natDegree = n by
    rwa [Fintype.card_fin] at this
  rw [← natDegree_map_eq_of_injective (vietaMap_injective (Fin n) R),
    map_vietaMap_generalPolynomial, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

end HilbertianFields.Symmetric
