/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelCharacterCoordinates
public import Nyll.JannsenWingberg.Cohomology.ModelTameCupStages
public import Mathlib.Algebra.Ring.NonZeroDivisors

/-! # Nonzero cup of the marked model scalar lines -/

public section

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

/-- The cup of the unramified and cyclotomic coordinate characters is nonzero
on a factorial model stage. The character chart is determined by the marked
Frobenius-period, cyclotomic generator, and regular generators. -/
theorem markedScalarCup_ne_zero_on_factorialPreimage
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (e : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero)
    (hx₁ : x₁.val = generator p h .wildOne)
    (he : ∀ c, e c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)))) :
    continuousH1CupClassLifted (e.symm (1, 0, 0)) (e.symm (0, 1, 0)) ≠ 0 := by
  let j := QuotientGroup.quotientMulEquivOfEq hJ
  let χ' := χ.comp j.symm.toMonoidHom
  have hχ' (t : T) : χ' (TamePresentation.stageProjection p M m t) = χ (quotientProj J t) := by
    have hj : j (quotientProj J t) = TamePresentation.stageProjection p M m t :=
      QuotientGroup.quotientMulEquivOfEq_mk hJ t
    change χ (j.symm (TamePresentation.stageProjection p M m t)) = _
    rw [← hj, j.symm_apply_apply]
  have hX : X =
      ((TamePresentation.stageProjection p M m).comp (tameProjection p h)).toMonoidHom.ker := by
    ext x
    change tameProjection p h x ∈ (J : Subgroup T) ↔
      TamePresentation.stageProjection p M m (tameProjection p h x) = 1
    rw [hJ]
    exact (QuotientGroup.eq_one_iff (N := TamePresentation.stageKernel p M m) _).symm
  have hFaces := exists_nonzero_marked_tame_cup_on_factorial_stage p hp h hM m χ'
    ((hχ' _).trans hχσ) ((hχ' _).trans hχτ) hh
  dsimp only at hFaces
  rw [← hX] at hFaces
  obtain ⟨a, b, hCup, hU, hX₀, hX₁⟩ := hFaces
  have hV (δ : Δ) :
      (MulAut.conjNormal (tameSection p h (s δ)) x₁).val =
        tameSection p h (s δ) * generator p h .wildOne * (tameSection p h (s δ))⁻¹ := by
    rw [MulAut.conjNormal_apply, hx₁]
  have ha : e a = (1, 0, 0) := by
    rw [he]
    exact Prod.ext (hU u hu).1 <| Prod.ext (hX₀ x₀ hx₀).1 <|
      funext fun δ => (hX₁ (s δ) _ (hV δ)).1
  have hb : e b = (0, 1, 0) := by
    rw [he]
    exact Prod.ext (hU u hu).2 <| Prod.ext (hX₀ x₀ hx₀).2 <|
      funext fun δ => (hX₁ (s δ) _ (hV δ)).2
  rw [← ha, ← hb, e.symm_apply_apply, e.symm_apply_apply]
  exact hCup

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

/-- In the actual marked character equivalence, the scalar cup has unit value
under the specified faithful integral trace. Its characters come from the
original factorial stage. The computed unit for the relator trace is transported
to this same specified trace by cancellation in the finite coefficient ring. -/
theorem isUnit_markedScalarCup_trace_on_factorialPreimage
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
    IsUnit (tr₀ (continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (1, 0, 0)) (E.symm (0, 1, 0)))) := by
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  have suppliedCup := exists_integral_marked_tame_cup_on_factorial_stage
    p f n depth hf g β a b J hp hM k hJ reps hReps χ hχσ hχτ hβ
  obtain ⟨ν, η, tr, _, _, hUnit, hU, hZero, hRegular⟩ := suppliedCup
  have hW (i : Fin n) (δ : Δ) :
      (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)).val =
        tameSection p f n depth g β a b (reps δ) *
          generator p f n depth g β a b (.inr i.succ) *
            (tameSection p f n depth g β a b (reps δ))⁻¹ := by
    change tameSection p f n depth g β a b (reps δ) * (x i.succ).val *
      (tameSection p f n depth g β a b (reps δ))⁻¹ = _
    rw [hx]
  have hν : E ν = (1, 0, 0) := by
    rw [hEval]
    exact Prod.ext (hU u hu).1 (Prod.ext (hZero (x 0) (hx 0)).1
      (funext fun i => funext fun δ => (hRegular i (reps δ) _ (hW i δ)).1))
  have hη : E η = (0, 1, 0) := by
    rw [hEval]
    exact Prod.ext (hU u hu).2 (Prod.ext (hZero (x 0) (hx 0)).2
      (funext fun i => funext fun δ => (hRegular i (reps δ) _ (hW i δ)).2))
  let z := continuousH1CupClassLifted (p := p ^ depth) (G := X)
    (E.symm (1, 0, 0)) (E.symm (0, 1, 0))
  have hz : IsUnit (tr z) := by
    change IsUnit (tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (1, 0, 0)) (E.symm (0, 1, 0))))
    rw [← hν, ← hη, E.symm_apply_apply, E.symm_apply_apply]
    exact hUnit
  have hRegularValue : IsRightRegular (tr₀ z) := by
    intro c d hcd
    have hEq : c • z = d • z := htr₀ (by
      simpa only [map_smul, smul_eq_mul] using hcd)
    apply hz.mul_right_cancel
    simpa only [map_smul, smul_eq_mul] using congrArg tr hEq
  exact hRegularValue.isUnit_of_finite

end JannsenWingberg.FiniteExtensionModel
