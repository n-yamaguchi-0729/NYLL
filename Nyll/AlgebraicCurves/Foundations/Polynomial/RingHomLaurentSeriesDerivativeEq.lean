/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Algebra.Module.RingHom
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LaurentChart

/-! # Transport of differentials along Laurent expansions -/

@[expose] public section

universe u v

theorem RingHom.laurentSeries_derivative_eq_of_kaehlerDifferential_D_eq_smul {R : Type u}
  {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    (Λ : A →+* LaurentSeries R) (hΛC : ∀ r : R, Λ (algebraMap R A r) = HahnSeries.C r)
    {t₀ : A} (ht₀ : Λ t₀ = HahnSeries.single 1 1) :
    (∀ g c : A, KaehlerDifferential.D R A g = c • KaehlerDifferential.D R A t₀ →
        LaurentSeries.derivative R (Λ g) = Λ c) ∧
      (Nontrivial R → KaehlerDifferential.D R A t₀ ≠ 0) := by
  let algR : Algebra R (LaurentSeries R) := (HahnSeries.C (Γ := ℤ) (R := R)).toAlgebra
  have scalar (r : R) (x : LaurentSeries R) :
      LaurentSeries.derivative R (r • x) = r • LaurentSeries.derivative R x :=
    map_smul (LaurentSeries.derivative R) r x
  let modR := algR.toModule
  let smulR := algR.toSMul
  let d : LaurentSeries R →ₗ[R] LaurentSeries R :=
    { toFun := LaurentSeries.derivative R
      map_add' := map_add _
      map_smul' := fun r x => by
        change LaurentSeries.derivative R (HahnSeries.C r * x) =
          HahnSeries.C r * LaurentSeries.derivative R x
        rw [HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul]
        exact scalar r x }
  let δ : Derivation R (LaurentSeries R) (LaurentSeries R) :=
    Derivation.mk' d fun x y => by
      change LaurentSeries.derivative R (x * y) = x • d y + y • d x
      rw [LaurentSeries.derivative_mul_def, mul_comm _ y]
      rfl
  have parameter : δ (Λ t₀) = 1 := by
    have h := LaurentSeries.derivative_single_one_mul R 1 1
    have h₁ : LaurentSeries.derivative R 1 = 0 := δ.map_one_eq_zero
    rw [mul_one, sub_self, Int.cast_one, HahnSeries.single_zero_one, mul_one, h₁,
      mul_zero, add_zero] at h
    rw [ht₀]
    exact h
  let alg : Algebra A (LaurentSeries R) := Λ.toAlgebra
  have tower : IsScalarTower R A (LaurentSeries R) := by
    refine IsScalarTower.of_algebraMap_eq (R := R) (S := A) (A := LaurentSeries R) ?_
    intro r
    change algebraMap R (LaurentSeries R) r = Λ (algebraMap R A r)
    rw [hΛC]
    rfl
  suffices chain : ∀ g c : A, KaehlerDifferential.D R A g = c • KaehlerDifferential.D R A t₀ →
      LaurentSeries.derivative R (Λ g) = Λ c by
    refine ⟨chain, fun hR vanish => ?_⟩
    have eq := chain 0 1 (by rw [map_zero, one_smul, vanish])
    rw [map_zero, map_zero, map_one] at eq
    exact zero_ne_one eq
  intro g c relation
  have selfTower := IsScalarTower.of_algebraMap_eq (R := R) (S := R)
    (A := LaurentSeries R) fun _ => rfl
  have changeBase := congrArg (KaehlerDifferential.map R R A (LaurentSeries R)) relation
  rw [map_smul, KaehlerDifferential.map_D, KaehlerDifferential.map_D,
    ← algebraMap_smul (LaurentSeries R)] at changeBase
  have eq := congrArg δ.liftKaehlerDifferential changeBase
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul] at eq
  change δ (Λ g) = Λ c * δ (Λ t₀) at eq
  rw [parameter, mul_one] at eq
  exact eq
