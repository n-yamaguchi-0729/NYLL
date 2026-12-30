/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralH1Reduction
public import Nyll.JannsenWingberg.Arithmetic.PadicGaloisIntegralH1Free
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction
public import Nyll.JannsenWingberg.FiniteAlgebra.CyclicReductionFree
public import Mathlib.SetTheory.Cardinal.Finite

/-! # The actual mod-p reduction of H1 for the original finite p-adic field -/

public section

open ClassFieldTower.ProP LocalFieldTheory ProCGroups.FiniteAlgebra
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

attribute [local instance] continuousH1ZModModule

local instance padicIntegralH1AbsoluteIsTopologicalGroup (K : Type*) [Field K] :
    IsTopologicalGroup Gal(SeparableClosure K/K) :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K (SeparableClosure K)))

local instance padicIntegralH1OpenIsTopologicalGroup (K : Type*) [Field K]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) :
    IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)

private theorem reduction_of_same_rank_equivs
    (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (d : ℕ)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (eQ : (Fin d → ZMod (m * k)) ≃ₗ[ZMod (m * k)]
      ContinuousH1ZMod (p := m * k) (G := G))
    (em : (Fin d → ZMod m) ≃ₗ[ZMod m] ContinuousH1ZMod (p := m) (G := G)) :
    Function.Surjective (reduceZModCharacter (G := G) (dvd_mul_right m k)) ∧
      ∀ z : ContinuousH1ZMod (p := m * k) (G := G),
        reduceZModCharacter (dvd_mul_right m k) z = 0 ↔
          ∃ w : ContinuousH1ZMod (p := m * k) (G := G), m • w = z := by
  let : NeZero m := ⟨hm.ne'⟩
  let : Finite (ContinuousH1ZMod (p := m) (G := G)) :=
    Finite.of_equiv (Fin d → ZMod m) em.toEquiv
  have hCard : Nat.card (ContinuousH1ZMod (p := m) (G := G)) = m ^ Nat.card (Fin d) := by
    rw [← Nat.card_congr em.toEquiv, Nat.card_fun, Nat.card_zmod]
  refine ⟨?_, reduceZModCharacter_eq_zero_iff_exists_nsmul m k hm hk eQ⟩
  exact surjective_of_cyclic_free_kernel m k hm hk eQ
    (reduceZModCharacterAddHom (G := G) (dvd_mul_right m k))
    (reduceZModCharacter_eq_zero_iff_nsmul_zero m k hm hk) hCard

private theorem primePower_reduction_of_same_rank_equivs
    (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) (d : ℕ)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hFreep : Nonempty ((Fin d → ZMod p) ≃ₗ[ZMod p]
      ContinuousH1ZMod (p := p) (G := G)))
    (hFreeq : Nonempty ((Fin d → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := G))) :
    Function.Surjective (reduceZModCharacter (G := G) (dvd_pow_self p hs.ne')) ∧
      ∀ z : ContinuousH1ZMod (p := p ^ s) (G := G),
        reduceZModCharacter (dvd_pow_self p hs.ne') z = 0 ↔
          ∃ w : ContinuousH1ZMod (p := p ^ s) (G := G), p • w = z := by
  let hp : p.Prime := Fact.out
  cases s with
  | zero => exact ((Nat.lt_irrefl 0) hs).elim
  | succ k =>
    let freeAt (r : ℕ) : Prop :=
      Nonempty ((Fin d → ZMod r) ≃ₗ[ZMod r] ContinuousH1ZMod (p := r) (G := G))
    have hFreeqSame : freeAt (p ^ (k + 1)) := hFreeq
    have hq' : freeAt (p * p ^ k) := Eq.mp (congrArg freeAt (pow_succ' p k)) hFreeqSame
    obtain ⟨ep⟩ := hFreep
    obtain ⟨eq⟩ := hq'
    have h := reduction_of_same_rank_equivs p (p ^ k) hp.pos (pow_pos hp.pos k) d eq ep
    let reductionAt (r : ℕ) : Prop := ∀ hDiv : p ∣ r,
      Function.Surjective (reduceZModCharacter (G := G) hDiv) ∧
        ∀ z : ContinuousH1ZMod (p := r) (G := G),
          reduceZModCharacter hDiv z = 0 ↔
            ∃ w : ContinuousH1ZMod (p := r) (G := G), p • w = z
    have hAll : reductionAt (p * p ^ k) := fun _ => h
    have hAll' : reductionAt (p ^ (k + 1)) :=
      Eq.mpr (congrArg reductionAt (pow_succ' p k)) hAll
    exact hAll' (dvd_pow_self p hs.ne')

/-- For the original p-adic field containing the specified primitive p^s root,
the actual H1 coefficient reduction is surjective, with kernel exactly p H1. -/
theorem padicFiniteExtension_integralH1_reduction
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (s : ℕ) (hs : 0 < s) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) :
    Function.Surjective (reduceZModCharacter (G := Gal(SeparableClosure K/K))
      (dvd_pow_self p hs.ne')) ∧
      ∀ z : ContinuousH1ZMod (p := p ^ s) (G := Gal(SeparableClosure K/K)),
        reduceZModCharacter (dvd_pow_self p hs.ne') z = 0 ↔
          ∃ w : ContinuousH1ZMod (p := p ^ s) (G := Gal(SeparableClosure K/K)), p • w = z := by
  let hp : p.Prime := Fact.out
  cases s with
  | zero => exact ((Nat.lt_irrefl 0) hs).elim
  | succ k =>
    have hζp : IsPrimitiveRoot (ζ ^ (p ^ k)) p :=
      IsPrimitiveRoot.pow (pow_pos hp.pos (k + 1)) hζ (pow_succ p k)
    have hFreep := nonempty_padicFiniteExtension_integralH1Equiv p K 1 (by decide)
      (show IsPrimitiveRoot (ζ ^ (p ^ k)) (p ^ 1) from by simpa only [pow_one] using hζp)
    have hFreeq := nonempty_padicFiniteExtension_integralH1Equiv p K (k + 1)
      (Nat.succ_pos k) hζ
    let freeAt (r : ℕ) : Prop :=
      Nonempty ((Fin (Module.finrank ℚ_[p] K + 2) → ZMod r) ≃ₗ[ZMod r]
        ContinuousH1ZMod (p := r) (G := Gal(SeparableClosure K/K)))
    have hFreepSame : freeAt (p ^ 1) := hFreep
    have hp' : freeAt p := Eq.mp (congrArg freeAt (pow_one p)) hFreepSame
    exact primePower_reduction_of_same_rank_equivs p (k + 1) (Nat.succ_pos k)
      (Module.finrank ℚ_[p] K + 2) hp' hFreeq

/-- On the actual marked open subgroup, reduction of the original integral
character module is onto with kernel p H1. The degree, root, projection,
section and finite quotient are the same as in its arithmetic free basis. -/
theorem markedPadic_integralH1_reduction
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (s : ℕ) (hs : 0 < s)
    {T : Type*} [Group T] [TopologicalSpace T]
    (π : Gal(SeparableClosure K/K) →ₜ* T)
    (t : T →ₜ* Gal(SeparableClosure K/K))
    (ht : π.comp t = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* (ZMod (p ^ s))ˣ)
    (hJ : J.toSubgroup ≤ χ.ker)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (hχ : ∀ g : Gal(SeparableClosure K/K), χ (π g) = hζ.autToPow K g) :
    Function.Surjective (reduceZModCharacter
      (G := (markedPreimage π J).toOpenSubgroup) (dvd_pow_self p hs.ne')) ∧
      ∀ z : ContinuousH1ZMod (p := p ^ s) (G := (markedPreimage π J).toOpenSubgroup),
        reduceZModCharacter (dvd_pow_self p hs.ne') z = 0 ↔
          ∃ w : ContinuousH1ZMod (p := p ^ s) (G := (markedPreimage π J).toOpenSubgroup),
            p • w = z := by
  let hp : p.Prime := Fact.out
  cases s with
  | zero => exact ((Nat.lt_irrefl 0) hs).elim
  | succ k =>
    let U := (markedPreimage π J).toOpenSubgroup
    let d := Module.finrank ℚ_[p] K * Nat.card (T ⧸ J.toSubgroup) + 2
    have hFreeq := nonempty_markedPadicIntegralH1Equiv p K (k + 1) (Nat.succ_pos k)
      π t ht J χ hJ hζ (fun g => by rw [hχ g]; exact (hζ.autToPow_spec K g).symm)
    have hζp : IsPrimitiveRoot (ζ ^ (p ^ k)) (p ^ 1) := by
      simpa only [pow_one] using
        (IsPrimitiveRoot.pow (pow_pos hp.pos (k + 1)) hζ (pow_succ p k))
    have hDiv : p ^ 1 ∣ p ^ (k + 1) := by
      simpa only [pow_one] using dvd_pow_self p (Nat.succ_ne_zero k)
    let χp : T →* (ZMod (p ^ 1))ˣ := (ZMod.unitsMap hDiv).comp χ
    have hJp : J.toSubgroup ≤ χp.ker := by
      intro j hj
      change ZMod.unitsMap hDiv (χ j) = 1
      rw [show χ j = 1 from hJ hj, map_one]
    have hχp (g : Gal(SeparableClosure K/K)) : χp (π g) = hζp.autToPow K g := by
      change ZMod.unitsMap hDiv (χ (π g)) = hζp.autToPow K g
      rw [hχ g]
      exact CyclotomicMarking.autToPow_unitsMap_of_dvd hDiv hζ hζp g
    have hFreep := nonempty_markedPadicIntegralH1Equiv p K 1 (by decide)
      π t ht J χp hJp hζp (fun g => by rw [hχp g]; exact (hζp.autToPow_spec K g).symm)
    let freeAt (r : ℕ) : Prop :=
      Nonempty ((Fin d → ZMod r) ≃ₗ[ZMod r] ContinuousH1ZMod (p := r) (G := U))
    have hFreepSame : freeAt (p ^ 1) := hFreep
    have hp' : freeAt p := Eq.mp (congrArg freeAt (pow_one p)) hFreepSame
    exact primePower_reduction_of_same_rank_equivs p (k + 1) (Nat.succ_pos k) d hp' hFreeq

end JannsenWingberg.Arithmetic
