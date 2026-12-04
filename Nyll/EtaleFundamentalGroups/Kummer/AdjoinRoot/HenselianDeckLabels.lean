/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RootsOfUnityFieldEmbedding
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The same prime-to-characteristic deck labels on both fibres -/

@[expose] public section

noncomputable section

open Polynomial IsLocalRing

namespace EtaleFundamentalGroups.Kummer

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable (n : ℕ+) (hn : IsUnit ((n : ℕ) : R))

include hn in
/-- Prime-to-residue-characteristic root labels reduce bijectively from the
actual Henselian base. -/
theorem rootsOfUnity_residue_bijective :
    Function.Bijective (restrictRootsOfUnity (IsLocalRing.residue R) (n : ℕ)) := by
  let k := IsLocalRing.ResidueField R
  let r := IsLocalRing.residue R
  let P : Polynomial R := X ^ (n : ℕ) - C 1
  have hder (a : R) (ha : IsUnit a) : IsUnit (P.derivative.eval a) := by
    simpa only [P, derivative_sub, derivative_C, sub_zero, derivative_X_pow, eval_mul,
      eval_C, eval_pow, eval_X] using hn.mul (ha.pow ((n : ℕ) - 1))
  constructor
  · intro x y hxy
    have hval : r ((x : Rˣ) : R) = r ((y : Rˣ) : R) :=
      congrArg (fun z : rootsOfUnity (n : ℕ) k ↦ ((z : kˣ) : k)) hxy
    have hdiff : ¬ IsUnit (((x : Rˣ) : R) - ((y : Rˣ) : R)) := by
      rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub]
      exact not_ne_iff.mpr (sub_eq_zero.mpr hval)
    apply rootsOfUnity.coe_injective
    exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub
      ((mem_rootsOfUnity_iff_isRoot (n : ℕ) (x : Rˣ)).mp x.property)
      ((mem_rootsOfUnity_iff_isRoot (n : ℕ) (y : Rˣ)).mp y.property)
      hdiff (hder _ (x : Rˣ).isUnit)
  · intro y
    obtain ⟨a₀, ha₀⟩ := IsLocalRing.residue_surjective ((y : kˣ) : k)
    have haUnit : IsUnit a₀ := (IsLocalRing.residue_ne_zero_iff_isUnit a₀).mp (by
      rw [ha₀]
      exact (y : kˣ).ne_zero)
    have haRoot : P.eval a₀ ∈ IsLocalRing.maximalIdeal R := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change r (P.eval a₀) = 0
      have hEval : P.eval a₀ = a₀ ^ (n : ℕ) - 1 := by
        simp only [P, eval_sub, eval_pow, eval_X, eval_C]
      rw [hEval, map_sub, map_pow, map_one]
      exact sub_eq_zero.mpr
        ((congrArg (fun x : k ↦ x ^ (n : ℕ)) ha₀).trans
          ((mem_rootsOfUnity' (n : ℕ) (y : kˣ)).mp y.property))
    obtain ⟨a, hp, ha⟩ := HenselianLocalRing.is_henselian P
      (monic_X_pow_sub_C 1 n.ne_zero) a₀ haRoot (hder a₀ haUnit)
    have hpow : a ^ (n : ℕ) = 1 := by
      simpa only [P, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hp
    refine ⟨rootsOfUnity.mkOfPowEq a hpow, ?_⟩
    apply rootsOfUnity.coe_injective
    have hared : r (a - a₀) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    rw [map_sub, ha₀, sub_eq_zero] at hared
    exact hared

include hn in
/-- The actual inclusion into an overfield with full roots preserves this same group. -/
theorem rootsOfUnity_generic_bijective [IsAlgClosed (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] (e : R →+* K) (he : Function.Injective e) :
    Function.Bijective (restrictRootsOfUnity e (n : ℕ)) := by
  let k := IsLocalRing.ResidueField R
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hnκ : IsUnit ((n : ℕ) : k) := by
    simpa only [map_natCast] using hn.map (IsLocalRing.residue R)
  let : NeZero ((n : ℕ) : k) := ⟨hnκ.ne_zero⟩
  have hb : Nat.card (rootsOfUnity (n : ℕ) R) = (n : ℕ) :=
    (Nat.card_congr (Equiv.ofBijective _ (rootsOfUnity_residue_bijective n hn))).trans
      (HasEnoughRootsOfUnity.natCard_rootsOfUnity k (n : ℕ))
  have hinj : Function.Injective (restrictRootsOfUnity e (n : ℕ)) := by
    intro ζ ζ' hζ
    apply rootsOfUnity.coe_injective
    apply he
    exact congrArg (fun z : rootsOfUnity (n : ℕ) K ↦ ((z : Kˣ) : K)) hζ
  apply hinj.bijective_of_nat_card_le
  rw [hb]
  exact card_rootsOfUnity K (n : ℕ)

include hn in
/-- A geometric residual field extension has the same root labels by the actual
composite ring map from the Henselian base. -/
theorem rootsOfUnity_special_bijective [IsAlgClosed (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] (i : IsLocalRing.ResidueField R →+* K) :
    Function.Bijective (restrictRootsOfUnity (i.comp (IsLocalRing.residue R)) (n : ℕ)) := by
  let k := IsLocalRing.ResidueField R
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  have hnκ : IsUnit ((n : ℕ) : k) := by
    simpa only [map_natCast] using hn.map (IsLocalRing.residue R)
  let : NeZero ((n : ℕ) : k) := ⟨hnκ.ne_zero⟩
  have hi := RamificationTheory.HilbertRamification.restrictRootsOfUnity_bijective_of_primitiveRoot
    i (n : ℕ) (HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (n : ℕ))
  have hcom : (restrictRootsOfUnity (i.comp (IsLocalRing.residue R)) (n : ℕ)).toFun =
      (restrictRootsOfUnity i (n : ℕ)) ∘
        (restrictRootsOfUnity (IsLocalRing.residue R) (n : ℕ)) := by
    funext ζ
    apply Subtype.ext
    apply Units.ext
    rfl
  change Function.Bijective (restrictRootsOfUnity (i.comp (IsLocalRing.residue R)) (n : ℕ)).toFun
  exact hcom.symm ▸ hi.comp (rootsOfUnity_residue_bijective n hn)

end EtaleFundamentalGroups.Kummer
