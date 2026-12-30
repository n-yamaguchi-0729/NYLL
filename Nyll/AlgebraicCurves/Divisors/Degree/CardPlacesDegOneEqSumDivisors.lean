/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantExtension
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Discriminant
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.ConstantExtension.SumDegFiberConstantsEqDeg
public import Nyll.AlgebraicCurves.Places.Residue.ConstantResidueRationality
public import Nyll.AlgebraicCurves.Places.Degree.FiniteSetOfDegEq

/-! # Counting rational places in a finite constant extension -/

@[expose] public section

open AlgebraicCurve Finset
open AlgebraicCurves.Places.Proofs.Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver.ProofAuxWs12

/-- Above a place of degree dividing the constant degree, all places are rational.
For other degrees no lift is rational. -/
theorem _root_.AlgebraicCurve.card_places_deg_one_eq_sum_divisors_of_constantFieldExtension
    {k k' F F' : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
    [Algebra k F] [Algebra F F'] [IsScalarTower k F F'] [Algebra.IsIntegral F F']
    [AlgebraicCurve.IsCurveOver k F] [Algebra.EssFiniteType k F]
    [AlgebraicCurve.IsCurveOver k' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap k' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic k y → y ∈ (algebraMap k F).range) :
    Nat.card {w : AlgebraicCurve.Place k' F' | w.deg = 1} =
      ∑ d ∈ Nat.divisors (Module.finrank k k'),
        d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d} := by
  classical
  have : PerfectField k := PerfectField.ofFinite
  have : Module.Finite k k' := Module.Finite.of_finite
  have : Algebra.IsSeparable k k' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FiniteType F F' :=
    ConstFieldDeg.finiteType_of_adjoin_range_eq_top (K := k) hgen
  have : FiniteDimensional F F' := Algebra.IsIntegral.finite
  have : Algebra.IsSeparable F F' :=
    ConstFieldDeg.isSeparable_of_adjoin_range_eq_top (K := k) hgen
  let n := Module.finrank k k'
  have pos : 0 < n := Module.finrank_pos
  have rational (W : Place k' F') :
      W.deg = 1 ↔ (W.restrictConstants F (K := k)).deg ∣ n := by
    constructor
    · intro h
      have eq := Place.deg_forgetConstants_eq_lcm (k := k) hgen W
      rw [Place.deg_forgetConstants, h, mul_one] at eq
      exact (Nat.dvd_lcm_right _ _).trans (dvd_of_eq eq.symm)
    · intro divides
      exact W.isRational_iff_deg_eq_one.mp
        (Place.isRational_of_constantExtension_degree_dvd hgen W divides)
  let P := fun d => (Place.finite_setOf_deg_eq k F d).toFinset
  let T := n.divisors.sigma fun d => (P d).sigma fun v => Place.fiberConstants k' F' v
  let lift : T → {W : Place k' F' | W.deg = 1} := fun t => ⟨t.val.2.2, by
    obtain ⟨⟨d, v, W⟩, h⟩ := t
    simp only [T, P, mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Place.mem_fiberConstants, Nat.mem_divisors] at h
    exact (rational W).mpr (by rw [h.2.2, h.2.1]; exact h.1.1)⟩
  have bij : Function.Bijective lift := by
    constructor
    · rintro ⟨⟨d, v, W⟩, hv⟩ ⟨⟨e, u, U⟩, hu⟩ eq
      have same : W = U := congrArg Subtype.val eq
      subst U
      simp only [T, P, mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Place.mem_fiberConstants] at hv hu
      obtain ⟨_, rfl, rfl⟩ := hv
      obtain ⟨_, rfl, rfl⟩ := hu
      rfl
    · rintro ⟨W, h⟩
      let v := W.restrictConstants F (K := k)
      refine ⟨⟨⟨v.deg, v, W⟩, ?_⟩, rfl⟩
      simp only [T, P, mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Place.mem_fiberConstants, Nat.mem_divisors]
      exact ⟨⟨(rational W).mp h, pos.ne'⟩, trivial, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective lift bij), Nat.card_eq_finsetCard]
  simp only [T, card_sigma]
  refine sum_congr rfl fun d hd => ?_
  rw [Nat.card_eq_card_finite_toFinset (Place.finite_setOf_deg_eq k F d), mul_comm,
    ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  have deg : v.deg = d := (Set.Finite.mem_toFinset _).mp hv
  have total := Place.sum_deg_fiberConstants_eq_deg_of_isCurveOver hgen hconst v
  have one (W : Place k' F') (h : W ∈ Place.fiberConstants k' F' v) :
      (W.deg : ℤ) = 1 := by
    norm_cast
    rw [rational, Place.mem_fiberConstants.mp h, deg]
    exact (Nat.mem_divisors.mp hd).1
  rw [sum_congr rfl one, sum_const, nsmul_eq_mul, mul_one, deg] at total
  exact_mod_cast total
