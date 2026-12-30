/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ArtinSchreierPolynomial
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Galois groups of irreducible Artin–Schreier equations

A single root splits an Artin–Schreier polynomial. When the polynomial
is irreducible, its splitting field therefore has prime degree and its
Galois group is cyclic of that order.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial ValuationTheory.DiscreteValuationField

variable {K : Type*} [Field K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]

/-- An irreducible Artin–Schreier polynomial in characteristic `p` has
Galois group isomorphic to the additive group of `ZMod p`. -/
theorem gal_artinSchreier_equiv {a : K} (hi : Irreducible (artinSchreierPolynomial p a)) :
    Nonempty ((artinSchreierPolynomial p a).Gal ≃* Multiplicative (ZMod p)) := by
  let f := artinSchreierPolynomial p a
  have : Fact (Irreducible f) := ⟨hi⟩
  let A := AdjoinRoot f
  let : Algebra K A := inferInstance
  let α := AdjoinRoot.root f
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have ha : aeval α f = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
  have hα : α ^ p - α = algebraMap K A a := by
    change aeval α (X ^ p - X - C a) = 0 at ha
    rwa [map_sub, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at ha
  have : IsSplittingField K A f := by
    constructor
    · simpa only [f, artinSchreierPolynomial, Polynomial.map_sub, Polynomial.map_pow,
        map_X, map_C] using artinSchreierPolynomial_splits_of_root p (algebraMap K A a) α hα
    · exact top_unique (AdjoinRoot.adjoinRoot_eq_top.ge.trans
        (Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
          (mem_rootSet.mpr ⟨hi.ne_zero, ha⟩))))
  have : FiniteDimensional K A := IsSplittingField.finiteDimensional A f
  have : IsGalois K A :=
    IsGalois.of_separable_splitting_field (artinSchreierPolynomial_separable p a)
  have hc : Nat.card Gal(A/K) = p := by
    rw [IsGalois.card_aut_eq_finrank K A, (AdjoinRoot.powerBasis hi.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, artinSchreierPolynomial, natDegree_sub_C,
      natDegree_X_pow_sub_X hp.out.one_lt]
  let e : Gal(A/K) ≃* Multiplicative (ZMod p) :=
    mulEquivOfPrimeCardEq hc (by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card])
  exact ⟨(IsSplittingField.algEquiv A f).autCongr.symm.trans e⟩

end HilbertianFields
