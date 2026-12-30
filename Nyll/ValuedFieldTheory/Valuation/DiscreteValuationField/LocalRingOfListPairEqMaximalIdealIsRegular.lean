/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # A regular pair from a discrete valuation quotient -/

@[expose] public section

open scoped Pointwise

namespace IsLocalRing

theorem exists_ofList_pair_eq_maximalIdeal_and_isRegular_of_isDiscreteValuationRing_quotient
    {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A] (ϖ : A) (hϖ : ϖ ∈
      IsLocalRing.maximalIdeal A) (hϖ0 : ϖ ≠ 0)
    [IsDomain (A ⧸ Ideal.span {ϖ})] [IsDiscreteValuationRing (A ⧸ Ideal.span {ϖ})] :
    ∃ t : A, Ideal.ofList [ϖ, t] = IsLocalRing.maximalIdeal A ∧ RingTheory.Sequence.IsRegular A [ϖ,
      t] := by
  let I : Ideal A := Ideal.span {ϖ}
  let B := A ⧸ I
  let q : A →+* B := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalHom q := IsLocalHom.of_surjective q hq
  obtain ⟨u, hu⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨t, rfl⟩ := hq u
  have hMax : (Ideal.span {q t}).comap q = maximalIdeal A :=
    (congrArg (Ideal.comap q) hu.maximalIdeal_eq.symm).trans
      (IsLocalRing.maximalIdeal_comap q)
  have hPair : Ideal.ofList [ϖ, t] = maximalIdeal A := by
    rw [Ideal.ofList_cons, Ideal.ofList_singleton, ← Ideal.comap_map_quotientMk I,
      Ideal.map_span, Set.image_singleton]
    exact hMax
  have ht : t ∈ maximalIdeal A := hMax ▸ Ideal.mem_span_singleton_self (q t)
  refine ⟨t, hPair, RingTheory.Sequence.IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A
    (fun r hr ↦ (List.mem_pair.mp hr).elim (· ▸ hϖ) (· ▸ ht)) ?_⟩
  have hSpan : ϖ • (⊤ : Ideal A) = I := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]
  let e : QuotSMulTop ϖ A ≃ₗ[A] B :=
    (Ideal.quotientEquivAlgOfEq A hSpan).toLinearEquiv
  have htRegular : IsSMulRegular B t := (IsRegular.of_ne_zero hu.ne_zero).left
  apply (RingTheory.Sequence.isWeaklyRegular_cons_iff A ϖ [t]).mpr
  exact ⟨(IsRegular.of_ne_zero hϖ0).left,
    (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).mpr
      ((e.isSMulRegular_congr t).mpr htRegular)⟩

end IsLocalRing
