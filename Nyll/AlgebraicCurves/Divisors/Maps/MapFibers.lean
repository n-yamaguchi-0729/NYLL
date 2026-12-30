/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Ramification.SumRamificationIndexMulInertiaDegAlong
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational

/-!
# Enumerating the points of a divisor fibre

A point of multiplicity m contributes a copy of Fin m. Keeping the
multiplicities separate instead gives an injective enumeration.
-/

public section

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Divisor.pushforwardAlong_single_one
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral) (W : AlgebraicCurve.Place K F')
    (hW : W.deg = 1) (_hV : (W.restrictAlong ψ hψ).deg = 1) :
    AlgebraicCurve.Divisor.pushforwardAlong ψ hψ (Finsupp.single W 1) =
      Finsupp.single (W.restrictAlong ψ hψ) 1 := by
  let : Algebra F F' := algebraAlong ψ
  have : IsScalarTower K F F' := isScalarTower_along ψ
  have : Algebra.IsIntegral F F' := isIntegral_along ψ hψ
  have residue : W.inertiaDegAlong ψ hψ = 1 :=
    ((W.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp
      (W.isRational_iff_deg_eq_one.mpr hW)).2
  simp only [Divisor.pushforwardAlong_single, residue, Nat.cast_one, mul_one]

theorem _root_.AlgebraicCurve.Divisor.pushforwardAlong_single_one_of_isAlgClosed
    {K F F' : Type*} [Field K] [IsAlgClosed K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [AlgebraicCurve.IsCurveOver K F]
    (ψ : F →ₐ[K] F') (hψ : ψ.toRingHom.IsIntegral) (hfin : AlgebraicCurve.FiniteAlong K ψ)
    (W : AlgebraicCurve.Place K F') :
    AlgebraicCurve.Divisor.pushforwardAlong ψ hψ (Finsupp.single W 1) =
      Finsupp.single (W.restrictAlong ψ hψ) 1 := by
  apply Divisor.pushforwardAlong_single_one
  · let : Algebra F F' := algebraAlong ψ
    have : IsScalarTower K F F' := isScalarTower_along ψ
    have : Algebra.IsIntegral F F' := isIntegral_along ψ hψ
    have : FiniteDimensional F F' := hfin
    have := Place.finite_residueField_of_finiteDimensional (F := F) W
    have := IsCurveOver.finiteResidue (K := K) (W.restrict F)
    have : Module.Finite K W.ResidueField := Module.Finite.trans (W.restrict F).ResidueField _
    exact W.deg_eq_one_of_isAlgClosed_of_finite
  · exact IsCurveOver.deg_eq_one_of_isAlgClosed _

namespace AlgebraicCurves.Divisors.Proofs.Divisor_exists_pullbackAlong_single_one_eq_sum
namespace PullbackEnum

theorem exists_fin_sum_eq_sum_nsmul {α M : Type*} [AddCommMonoid M] (s : Finset α)
    (e : α → ℕ) (f : α → M) :
    ∀ n : ℕ, ∑ a ∈ s, e a = n →
      ∃ W : Fin n → α, (∀ i, W i ∈ s) ∧ ∑ i, f (W i) = ∑ a ∈ s, e a • f a := by
  classical
  intro n count
  let I := Σ a : ↥s, Fin (e a)
  have size : Fintype.card I = n := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]
    rw [Finset.sum_coe_sort s e, count]
  let u : Fin n ≃ I := (Fintype.equivFinOfCardEq size).symm
  refine ⟨fun i => (u i).1, fun i => (u i).1.property, ?_⟩
  trans ∑ p : I, f p.1
  · exact Fintype.sum_equiv u _ _ fun _ => rfl
  · rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact Finset.sum_coe_sort s (fun a => e a • f a)

end PullbackEnum

theorem _root_.AlgebraicCurve.Divisor.exists_pullbackAlong_single_one_eq_sum
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [AlgebraicCurve.HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hFI : AlgebraicCurve.FundamentalIdentityAlong K
      φ hφ)
    (P : AlgebraicCurve.Place K F) (hdegP : P.deg = 1)
    (hdeg1 : ∀ w : AlgebraicCurve.Place K F', w.restrictAlong φ hφ = P → w.deg = 1)
    (n : ℕ) (hn : AlgebraicCurve.finrankAlong K φ = n) :
    ∃ W : Fin n → AlgebraicCurve.Place K F',
      AlgebraicCurve.Divisor.pullbackAlong φ hφ (Finsupp.single P 1) = ∑ i, Finsupp.single (W i) 1 ∧
        ∀ i, (W i).restrictAlong φ hφ = P := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have : FundamentalIdentity K F F' := hFI
  let weight (w : Place K F') := w.ramificationIndexAlong φ * w.deg
  have count : ∑ w ∈ Place.fiberAlong φ hφ P, weight w = n := by
    have total := FundamentalIdentity.sum_ramificationIndex_mul_deg (F' := F') P
    rw [hdegP, Nat.cast_one, mul_one, show Module.finrank F F' = n from hn] at total
    change ∑ w ∈ P.fiber F', w.ramificationIndex F * w.deg = n
    exact_mod_cast total
  obtain ⟨W, inside, expand⟩ := PullbackEnum.exists_fin_sum_eq_sum_nsmul
    (Place.fiberAlong φ hφ P) weight (fun w => (Finsupp.single w 1 : Divisor K F')) n count
  refine ⟨W, ?_, fun i => Place.mem_fiberAlong.mp (inside i)⟩
  rw [expand, Divisor.pullbackAlong_single]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [weight, hdeg1 w (Place.mem_fiberAlong.mp hw), mul_one, one_mul,
    Finsupp.smul_single, nsmul_eq_mul]

end AlgebraicCurves.Divisors.Proofs.Divisor_exists_pullbackAlong_single_one_eq_sum

namespace AlgebraicCurve.Divisor

theorem exists_pullbackAlong_single_restrictAlong_eq_single_add_sum_of_ramificationIndexAlong_eq_one
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ) (hsep : SeparableAlong
      K φ)
    (n : ℕ) (hn : finrankAlong K φ = n + 1)
    (hinert : ∀ W : Place K F', W.inertiaDegAlong φ hφ = 1)
    (W₀ : Place K F') (he : W₀.ramificationIndexAlong φ = 1) :
    ∃ (k : ℕ) (W : Fin k → Place K F') (e : Fin k → ℕ),
      (∀ j, 0 < e j) ∧ ∑ j, e j = n ∧ Function.Injective W ∧
      (∀ j, W j ≠ W₀) ∧ (∀ j, (W j).restrictAlong φ hφ = W₀.restrictAlong φ hφ) ∧
      (∀ W' : Place K F', W'.restrictAlong φ hφ = W₀.restrictAlong φ hφ → W' = W₀ ∨ ∃ j, W' = W j) ∧
      (∀ j, (W j).ramificationIndexAlong φ = e j) ∧
      Divisor.pullbackAlong φ hφ (Finsupp.single (W₀.restrictAlong φ hφ) 1) =
        Finsupp.single W₀ 1 + ∑ j, (e j : ℤ) • Finsupp.single (W j) 1 := by
  classical
  let S := Place.fiberAlong φ hφ (W₀.restrictAlong φ hφ)
  let T := S.erase W₀
  let u : Fin T.card ≃ ↥T := T.equivFin.symm
  let W (i : Fin T.card) : Place K F' := u i
  have inj : Function.Injective W := Subtype.val_injective.comp u.injective
  have point (i : Fin T.card) : W i ≠ W₀ ∧ W i ∈ S := Finset.mem_erase.mp (u i).property
  have image : Finset.univ.image W = T := by
    ext w
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact (u i).property
    · intro hw
      obtain ⟨i, hi⟩ := u.surjective ⟨w, hw⟩
      exact ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
  have split : S = insert W₀ (Finset.univ.image W) := by
    rw [image]
    exact (Finset.insert_erase (show W₀ ∈ S from Place.mem_fiberAlong.mpr rfl)).symm
  have absent : W₀ ∉ Finset.univ.image W := by
    rw [image]
    exact Finset.notMem_erase _ _
  refine ⟨T.card, W, fun i => (W i).ramificationIndexAlong φ, ?_, ?_, inj,
    fun i => (point i).1, fun i => Place.mem_fiberAlong.mp (point i).2, ?_, fun _ => rfl, ?_⟩
  · intro i
    let : Algebra F F' := algebraAlong φ
    have : IsScalarTower K F F' := isScalarTower_along φ
    have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
    exact (W i).ramificationIndex_pos (F := F)
  · have total := Place.sum_ramificationIndexAlong_mul_inertiaDegAlong φ hφ hfin hsep
      (W₀.restrictAlong φ hφ)
    change ∑ w ∈ S, (w.ramificationIndexAlong φ : ℤ) * w.inertiaDegAlong φ hφ =
      (finrankAlong K φ : ℤ) at total
    rw [split, Finset.sum_insert absent, Finset.sum_image inj.injOn, hn, he] at total
    simp only [hinert, Nat.cast_one, mul_one, Nat.cast_add] at total
    rw [add_comm (1 : ℤ)] at total
    exact_mod_cast (add_right_cancel total)
  · intro w hw
    have mem : w ∈ S := Place.mem_fiberAlong.mpr hw
    rw [split, Finset.mem_insert, Finset.mem_image] at mem
    exact mem.imp_right fun ⟨i, _, hi⟩ => ⟨i, hi.symm⟩
  · rw [pullbackAlong_single]
    change (∑ w ∈ S, Finsupp.single w (1 * (w.ramificationIndexAlong φ : ℤ))) = _
    rw [split, Finset.sum_insert absent, Finset.sum_image inj.injOn]
    simp only [he, Nat.cast_one, one_mul, Finsupp.smul_single, smul_eq_mul, mul_one]

end AlgebraicCurve.Divisor
