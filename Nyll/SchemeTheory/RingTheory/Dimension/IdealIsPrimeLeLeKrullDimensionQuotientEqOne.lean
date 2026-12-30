/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.IdealMemMemRadicalSpanSingletonIsPrime
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-! # An integral curve through two closed points of an affine variety -/

public section

universe u v

open AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
open Ideal_height_add_ringKrullDim_quotient_eq_ringKrullDim_of_finiteType.P2mDimFormula
  (exists_ringKrullDim_eq_natCast)

private theorem curveThroughDistinct (k : Type u) [Field k] [IsAlgClosed k]
    {A : Type v} [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (m n : Ideal A) [m.IsMaximal] [n.IsMaximal] (hne : m ≠ n) :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m ∧ P ≤ n ∧ ringKrullDim (A ⧸ P) = 1 := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let common : Ideal A → Prop := fun I => I.IsPrime ∧ I ≤ m ∧ I ≤ n
  obtain ⟨P, hP⟩ := exists_maximal_of_wellFoundedGT common
    ⟨⊥, Ideal.isPrime_bot, bot_le, bot_le⟩
  obtain ⟨hp, hm, hn⟩ := hP.1
  let : P.IsPrime := hp
  refine ⟨P, hp, hm, hn, ?_⟩
  let π : A →+* A ⧸ P := Ideal.Quotient.mk P
  have imageMax (I : Ideal A) [I.IsMaximal] (hi : P ≤ I) : (I.map π).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hi)
  have hm' : (m.map π).IsMaximal := imageMax m hm
  have hn' : (n.map π).IsMaximal := imageMax n hn
  have different : m.map π ≠ n.map π := by
    intro e
    exact hne ((Ideal.comap_map_mk hm).symm.trans
      ((congrArg (Ideal.comap π) e).trans (Ideal.comap_map_mk hn)))
  obtain ⟨d, hd⟩ := exists_ringKrullDim_eq_natCast k (A ⧸ P)
  have positive : d ≠ 0 := by
    intro hz
    have bound : ((m.map π).height : WithBot ℕ∞) = 0 := by
      change ((m.map (Ideal.Quotient.mk P)).height : WithBot ℕ∞) = 0
      rw [← Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_quotient_eq_height_map_quotientMk
        k P m inferInstance hm, hd, hz, Nat.cast_zero]
    have trivialImage : m.map π = ⊥ :=
      Ideal.height_eq_zero_iff_eq_bot.mp (by exact_mod_cast bound)
    exact different (hm'.eq_of_le hn'.isPrime.ne_top (trivialImage.le.trans bot_le))
  by_cases one : d = 1
  · rw [hd, one, Nat.cast_one]
  have large : 2 ≤ ringKrullDim (A ⧸ P) := by
    rw [hd]
    exact_mod_cast (show 2 ≤ d by omega)
  obtain ⟨f, hfm, hfn, hf, prime⟩ :=
    Ideal.exists_mem_and_mem_and_radical_span_singleton_isPrime k large (m.map π) (n.map π)
      different
  let Q : Ideal (A ⧸ P) := (Ideal.span {f}).radical
  have below (I : Ideal A) [I.IsMaximal] (hi : P ≤ I) (hfi : f ∈ I.map π) :
      Q.comap π ≤ I := by
    have incl : Q ≤ I.map π := (Ideal.IsPrime.radical_le_iff (imageMax I hi).isPrime).mpr
      ((Ideal.span_singleton_le_iff_mem _).mpr hfi)
    exact (Ideal.comap_mono incl).trans (Ideal.comap_map_mk hi).le
  let : Q.IsPrime := prime
  have lifted : common (Q.comap π) :=
    ⟨Ideal.comap_isPrime Q π, below m hm hfm, below n hn hfn⟩
  have reverse : Q.comap π ≤ P := hP.2 lifted (by
    intro x hx
    change Ideal.Quotient.mk P x ∈ Q
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Q.zero_mem)
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective f
  have hxp : x ∈ P := reverse (by
    change Ideal.Quotient.mk P x ∈ Q
    rw [hx]
    exact Ideal.le_radical (Ideal.subset_span (Set.mem_singleton f)))
  exact (hf (hx.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hxp))).elim

/-- A positive-dimensional integral affine variety admits an integral curve through any
two closed points, including coincident points. -/
theorem Ideal.exists_isPrime_le_and_le_and_ringKrullDim_quotient_eq_one
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (hA : 1 ≤ ringKrullDim A)
    (m₀ m₁ : Ideal A) [m₀.IsMaximal] [m₁.IsMaximal] :
    ∃ P : Ideal A, P.IsPrime ∧ P ≤ m₀ ∧ P ≤ m₁ ∧ ringKrullDim (A ⧸ P) = 1 := by
  by_cases same : m₀ = m₁
  · subst m₁
    have witness : ∃ x ∈ m₀, x ≠ (0 : A) := by
      by_contra! h
      have e : m₀ = ⊥ := bot_unique fun x hx => Ideal.mem_bot.mpr (h x hx)
      have field : IsField A := Ring.isField_iff_maximal_bot.mpr
        (e ▸ (inferInstance : m₀.IsMaximal))
      rw [ringKrullDim_eq_zero_of_isField field] at hA
      exact absurd hA (by decide)
    obtain ⟨x, hx, hx0⟩ := witness
    let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k) (B := A)
    let η : PrimeSpectrum A := ⟨⊥, Ideal.isPrime_bot⟩
    have mem : η ∈ PrimeSpectrum.basicOpen x := fun h => hx0 (Ideal.mem_bot.mp h)
    obtain ⟨y, hy, _, hyx⟩ := Stacks.Spectrum.LocalDimension.exists_isMaximal_mem
      (PrimeSpectrum.basicOpen x).isOpen mem
    change x ∉ y.asIdeal at hyx
    have diff : m₀ ≠ y.asIdeal := fun e => hyx (e ▸ hx)
    obtain ⟨P, hp, h, _, hd⟩ := curveThroughDistinct k m₀ y.asIdeal diff
    exact ⟨P, hp, h, h, hd⟩
  · exact curveThroughDistinct k m₀ m₁ same
