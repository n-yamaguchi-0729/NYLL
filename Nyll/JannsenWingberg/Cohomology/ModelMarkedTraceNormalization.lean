/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelMarkedScalarCup
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Ring.Units

/-! # Normalizing the actual model trace on the marked scalar plane -/

public section

noncomputable section

namespace JannsenWingberg

/-- Two specified linear traces with unit values on the same element differ
by the actual ratio of those units when the first trace is injective. The
original module and both traces are retained. -/
theorem exists_unit_multiple_of_trace_unit_values
    {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (tr₀ tr : V →ₗ[R] R) (htr₀ : Function.Injective tr₀) (z : V)
    (hz₀ : IsUnit (tr₀ z)) (hz : IsUnit (tr z)) :
    ∃ c : Rˣ, ∀ v : V, tr v = (c : R) * tr₀ v := by
  let u₀ : Rˣ := hz₀.unit
  let u : Rˣ := hz.unit
  have hu₀ : (u₀ : R) = tr₀ z := hz₀.unit_spec
  have hu : (u : R) = tr z := hz.unit_spec
  let c : Rˣ := u * u₀⁻¹
  have hGenerate (v : V) : v = ((↑u₀⁻¹ : R) * tr₀ v) • z := by
    apply htr₀
    rw [map_smul, smul_eq_mul, ← hu₀, mul_right_comm, Units.inv_mul, one_mul]
  refine ⟨c, fun v => ?_⟩
  calc
    tr v = tr (((↑u₀⁻¹ : R) * tr₀ v) • z) := congrArg tr (hGenerate v)
    _ = ((↑u₀⁻¹ : R) * tr₀ v) * tr z := by rw [map_smul, smul_eq_mul]
    _ = (c : R) * tr₀ v := by
      rw [← hu]
      change ((↑u₀⁻¹ : R) * tr₀ v) * (u : R) =
        ((u : R) * (↑u₀⁻¹ : R)) * tr₀ v
      ring

end JannsenWingberg

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- Rescale the specified injective trace so that the unramified/cyclotomic
ordered cup is `-1`. The nonzero scalar comes from the actual marked model cup;
the character chart and the underlying cohomology classes are unchanged. -/
theorem exists_normalized_markedH2Trace
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (hEval : ∀ a, E a = (a (Additive.ofMul u), a (Additive.ofMul x₀),
      fun δ => a (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (tr₀ : continuousCohomologyZModPLifted p X 2 →ₗ[R] R)
    (htr₀ : Function.Injective tr₀) :
    ∃ (c : R) (tr : continuousCohomologyZModPLifted p X 2 →ₗ[R] R),
      c ≠ 0 ∧ tr = c • tr₀ ∧ Function.Injective tr ∧
      tr (continuousH1CupClassLifted (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1 := by
  let z := continuousH1CupClassLifted (E.symm (1, 0, 0)) (E.symm (0, 1, 0))
  have hz : z ≠ 0 := markedScalarCup_ne_zero_on_factorialPreimage p h J hp hM m hJ
    s χ hχσ hχτ hh u x₀ x₁ E hu hx₀ hx₁ hEval
  have hValue : tr₀ z ≠ 0 := fun hZero => hz (htr₀ (hZero.trans tr₀.map_zero.symm))
  let c : R := -(tr₀ z)⁻¹
  have hc : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hValue)
  let tr := c • tr₀
  have htr : Function.Injective tr := by
    intro x y hxy
    apply htr₀
    apply mul_left_cancel₀ hc
    exact hxy
  refine ⟨c, tr, hc, rfl, htr, ?_⟩
  change -(tr₀ z)⁻¹ * tr₀ z = -1
  rw [neg_mul, inv_mul_cancel₀ hValue]

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open ClassFieldTower.Cohomology ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- Normalize the specified integral trace by a unit, keeping its exact
character equivalence and cohomology classes. The original factorial-stage cup
calculation supplies the unit value, and the ordered marked scalar cup becomes
`-1` under this explicitly related trace. -/
theorem exists_normalized_integral_markedH2Trace
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (u : X) (x : Fin (n + 1) → X) (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hu : u.val = tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M k))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (tr₀ : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (htr₀ : Function.Injective tr₀) :
    ∃ (c : Rˣ) (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R),
      tr = (c : R) • tr₀ ∧ Function.Injective tr ∧
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
        (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1 := by
  let z := continuousH1CupClassLifted (p := p ^ depth) (G := X)
    (E.symm (1, 0, 0)) (E.symm (0, 1, 0))
  have hValue : IsUnit (tr₀ z) := isUnit_markedScalarCup_trace_on_factorialPreimage
    p f n depth hf g β a b J hp hM k hJ reps hReps χ hχσ hχτ hβ
      u x E hu hx hEval tr₀ htr₀
  let c : Rˣ := -hValue.unit⁻¹
  let tr := (c : R) • tr₀
  have htr : Function.Injective tr := by
    intro y z hyz
    apply htr₀
    apply c.isUnit.mul_left_cancel
    exact hyz
  refine ⟨c, tr, rfl, htr, ?_⟩
  change ((-hValue.unit⁻¹ : Rˣ) : R) * tr₀ z = -1
  rw [Units.val_neg, neg_mul, hValue.val_inv_mul]

end JannsenWingberg.FiniteExtensionModel
