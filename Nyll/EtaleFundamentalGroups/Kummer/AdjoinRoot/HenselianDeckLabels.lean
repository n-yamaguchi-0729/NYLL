/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Ramification.HilbertRamification.RootsOfUnityFieldEmbedding
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import StacksFrontier.RingTheory.DiscreteValuationRing.StrictlyHenselianKummerUnits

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
    have haRoot : IsLocalRing.residue R a₀ ^ (n : ℕ) = IsLocalRing.residue R 1 := by
      rw [ha₀, map_one]
      exact (mem_rootsOfUnity' (n : ℕ) (y : kˣ)).mp y.property
    obtain ⟨a, hpow, ha⟩ := Stacks.StrictlyHenselianKummer.exists_pow_eq_of_residue
      R hn 1 a₀ haRoot haUnit
    refine ⟨rootsOfUnity.mkOfPowEq a hpow, ?_⟩
    apply rootsOfUnity.coe_injective
    exact ha.trans ha₀

include hn in
/-- The actual inclusion into an overfield with full roots preserves this same group. -/
theorem rootsOfUnity_generic_bijective [IsSepClosed (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] (e : R →+* K) (he : Function.Injective e) :
    Function.Bijective (restrictRootsOfUnity e (n : ℕ)) := by
  let : IsDomain R := he.isDomain e
  let : NeZero (n : ℕ) := ⟨n.ne_zero⟩
  obtain ⟨z, hz⟩ := Stacks.StrictlyHenselianKummer.exists_isPrimitiveRoot R hn
  have hinj : Function.Injective (restrictRootsOfUnity e (n : ℕ)) := by
    intro ζ ζ' hζ
    apply rootsOfUnity.coe_injective
    apply he
    exact congrArg (fun z : rootsOfUnity (n : ℕ) K ↦ ((z : Kˣ) : K)) hζ
  apply hinj.bijective_of_nat_card_le
  rw [hz.card_rootsOfUnity]
  exact card_rootsOfUnity K (n : ℕ)

include hn in
/-- A geometric residual field extension has the same root labels by the actual
composite ring map from the Henselian base. -/
theorem rootsOfUnity_special_bijective [IsSepClosed (IsLocalRing.ResidueField R)]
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
