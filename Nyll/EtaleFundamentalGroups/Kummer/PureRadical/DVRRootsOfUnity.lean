/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.TameRamification.StandardExample
import StacksFrontier.RingTheory.DiscreteValuationRing.Kummer.IntermediateFields

/-!
# Roots of unity in a tame pure-radical DVR extension

This file supplies the non-Henselian roots-of-unity input in the DVR form of
Stacks Project, Lemma 15.115.6 (tag `09EV`).  If a uniformizer acquires an
`n`-th root and `n` is a unit in the base DVR, then every `n`-th root of unity
in the resulting pure-radical field already belongs to the base fraction
field.

We identify the given field with the standard Kummer extension by sending
its distinguished root to the chosen generator. Stacks 09EV gives descent
in the standard presentation when the degree is at least two.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial

universe u v w

open Stacks.KummerExtension

/-- In a tame pure-uniformizer extension of DVR fraction fields, every root
of unity whose order divides the radical degree descends to the base field.

All hypotheses are source data of the pure-radical presentation.  In
particular, no Henselian or roots-of-unity descent assumption is used. -/
theorem rootOfUnity_mem_fractionBase_of_dvr_pureRadical
    {V : Type u} {K : Type v} {L : Type w}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field K] [Field L]
    [Algebra V K] [IsFractionRing V K]
    [Algebra K L]
    [FiniteDimensional K L]
    {n : ℕ} (hn : 0 < n) (hnUnit : IsUnit (n : V))
    (pi : V) (hpi : Prime pi)
    (alpha : L)
    (hdegree : Module.finrank K L = n)
    (halphaPow : alpha ^ n = algebraMap K L (algebraMap V K pi))
    (zeta : L) (hzetaPow : zeta ^ n = 1) :
    zeta ∈ Set.range (algebraMap K L) := by
  by_cases hnOne : n = 1
  · rw [hnOne, pow_one] at hzetaPow
    exact ⟨1, (map_one (algebraMap K L)).trans hzetaPow.symm⟩
  have hnTwo : 2 ≤ n := by omega
  have hcop := AlgebraicGeometry.ringChar_residue_coprime_of_isUnit n hnUnit
  have : Fact (Irreducible (kummerPoly K pi n)) :=
    ⟨kummerPoly_irreducible K pi n hn hpi.irreducible⟩
  let f : K1 K pi n →ₐ[K] L := by
    apply AdjoinRoot.liftAlgHom (kummerPoly K pi n) (Algebra.ofId K L) alpha
    simp only [kummerPoly, Algebra.toRingHom_ofId, eval₂_sub, eval₂_X_pow,
      halphaPow, eval₂_C, sub_self]
  have hdim : Module.finrank K (K1 K pi n) = Module.finrank K L :=
    (finrank_K1 K pi n hnTwo hpi.irreducible).trans hdegree.symm
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := f.toLinearMap)).mp f.injective
  obtain ⟨z, hz⟩ := hsurj zeta
  have hzPow : z ^ n = 1 := by
    apply f.injective
    change f (z ^ n) = f 1
    rw [map_pow, hz, hzetaPow, map_one]
  obtain ⟨c, hc⟩ := mem_algebraMap_range_of_pow_eq_one_K1 K pi n hnTwo
    hpi.irreducible hcop z hzPow
  exact ⟨c, (f.commutes c).symm.trans ((congrArg f hc).trans hz)⟩

end EtaleFundamentalGroups.Kummer
