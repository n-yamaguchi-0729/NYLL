/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerPresentation
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option

/-! # The scalar and regular basis behind the model first quotient -/

public section

namespace JannsenWingberg.Model

variable (p : ℕ) [Fact p.Prime]
local notation "R" => ZMod p

/-- Enumerate the unramified and cyclotomic entries first, in that order, and then
use the prescribed enumeration of the regular coordinates. -/
@[expose] def scalarFirstCoordinatesIndex {Δ : Type*} {n : ℕ} (ε : Fin n ≃ Δ) :
    Fin (n + 2) ≃ Option (Option Δ) :=
  (finSuccEquiv (n + 1)).trans
    (Equiv.optionCongr ((finSuccEquiv n).trans (Equiv.optionCongr ε)))

/-- The first index selects the unramified coordinate. -/
theorem scalarFirstCoordinatesIndex_zero {Δ : Type*} {n : ℕ} (ε : Fin n ≃ Δ) :
    scalarFirstCoordinatesIndex ε 0 = none := by
  change Equiv.optionCongr ((finSuccEquiv n).trans (Equiv.optionCongr ε))
    (finSuccEquiv (n + 1) 0) = none
  rw [finSuccEquiv_zero]
  rfl

/-- The second index selects the cyclotomic coordinate. -/
theorem scalarFirstCoordinatesIndex_one {Δ : Type*} {n : ℕ} (ε : Fin n ≃ Δ) :
    scalarFirstCoordinatesIndex ε 1 = some none := by
  change Equiv.optionCongr ((finSuccEquiv n).trans (Equiv.optionCongr ε))
    (finSuccEquiv (n + 1) (0 : Fin (n + 1)).succ) = some none
  rw [finSuccEquiv_succ]
  change some (Equiv.optionCongr ε (finSuccEquiv n 0)) = some none
  rw [finSuccEquiv_zero]
  rfl

/-- Reading the scalar and regular entries as one additive tuple preserves the
multiplicative group structure of the marked coordinate quotient. -/
@[expose] def scalarFirstCoordinatesTuples (Δ : Type*) :
    ScalarFirstCoordinates p Δ ≃* Multiplicative ((R × R) × (Δ → R)) where
  toFun x := Multiplicative.ofAdd ((x.1.toAdd, x.2.toAdd.1), x.2.toAdd.2)
  invFun v := (Multiplicative.ofAdd v.toAdd.1.1,
    Multiplicative.ofAdd (v.toAdd.1.2, v.toAdd.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The basis underlying the indexed model quotient splits the two scalar coordinates
from the regular profiles. Its scalar projection is the ordered pair of marked entries. -/
theorem exists_scalarFirstCoordinatesBasis {Δ : Type*} {d : ℕ}
    (ν : Fin d ≃ Option (Option Δ)) :
    let i₀ := ν.symm none
    let i₁ := ν.symm (some none)
    let V := (R × R) × (Δ → R)
    ∃ b : Module.Basis (Fin d) R V,
      (∀ i, scalarFirstCoordinatesPi p ν
        ((scalarFirstCoordinatesTuples p Δ).symm (Multiplicative.ofAdd (b i))) =
        finiteClassTwoBasis i) ∧
      ∀ i, (b i).1 = (if i = i₀ then 1 else 0, if i = i₁ then 1 else 0) := by
  intro i₀ i₁ V
  let μ := (scalarFirstCoordinatesTuples p Δ).symm.trans (scalarFirstCoordinatesPi p ν)
  let μA : V ≃+ (Fin d → R) := μ.toAdditive
  let e : V ≃ₗ[R] (Fin d → R) :=
    LinearEquiv.ofBijective (μA.toAddMonoidHom.toZModLinearMap p) μA.bijective
  let b := (Pi.basisFun R (Fin d)).map e.symm
  have he (i : Fin d) : e (b i) = Pi.single i 1 := by
    simp only [b, Module.Basis.map_apply, e.apply_symm_apply, Pi.basisFun_apply]
  have hμ (v : V) (i : Fin d) :
      e v i = (ν i).elim v.1.1 (fun j => j.elim v.1.2 v.2) := by
    change (scalarFirstCoordinatesPi p ν
      ((scalarFirstCoordinatesTuples p Δ).symm (Multiplicative.ofAdd v))).toAdd i = _
    exact scalarFirstCoordinatesPi_apply p ν
      ((scalarFirstCoordinatesTuples p Δ).symm (Multiplicative.ofAdd v)) i
  refine ⟨b, ?_, ?_⟩
  · intro i
    exact congrArg Multiplicative.ofAdd (he i)
  · intro i
    have hv₀ := congrFun (he i) i₀
    have hv₁ := congrFun (he i) i₁
    have hν₀ : ν i₀ = none := ν.apply_symm_apply none
    have hν₁ : ν i₁ = some none := ν.apply_symm_apply (some none)
    rw [hμ, hν₀] at hv₀
    rw [hμ, hν₁] at hv₁
    apply Prod.ext
    · simpa only [Option.elim_none, Pi.single_apply, eq_comm] using hv₀
    · simpa only [Option.elim_some, Option.elim_none, Pi.single_apply, eq_comm] using hv₁

/-- In the concrete enumeration the scalar basis vectors have ordered indices
zero and one, so the scalar exterior coordinate uses the same order as the cup. -/
theorem exists_orderedScalarFirstCoordinatesBasis {Δ : Type*} {n : ℕ}
    (ε : Fin n ≃ Δ) :
    let ν := scalarFirstCoordinatesIndex ε
    let V := (R × R) × (Δ → R)
    ∃ b : Module.Basis (Fin (n + 2)) R V,
      (∀ i, scalarFirstCoordinatesPi p ν
        ((scalarFirstCoordinatesTuples p Δ).symm (Multiplicative.ofAdd (b i))) =
        finiteClassTwoBasis i) ∧
      (0 : Fin (n + 2)) < 1 ∧
      ∀ i, (b i).1 = (if i = 0 then 1 else 0, if i = 1 then 1 else 0) := by
  intro ν V
  obtain ⟨b, hb, hScalar⟩ := exists_scalarFirstCoordinatesBasis p ν
  have h₀ : ν.symm none = 0 :=
    ν.symm_apply_eq.mpr (scalarFirstCoordinatesIndex_zero ε).symm
  have h₁ : ν.symm (some none) = 1 :=
    ν.symm_apply_eq.mpr (scalarFirstCoordinatesIndex_one ε).symm
  refine ⟨b, hb, ?_, ?_⟩
  · exact Fin.zero_lt_one
  · intro i
    rw [h₀, h₁] at hScalar
    exact hScalar i

end JannsenWingberg.Model
