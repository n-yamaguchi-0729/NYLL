/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PerfectCup
public import Nyll.JannsenWingberg.Cohomology.IntegralCupAlternating
public import Nyll.JannsenWingberg.Cohomology.ModelMarkedMixedCup
public import Nyll.JannsenWingberg.FiniteAlgebra.MarkedProductBilinearForm

/-! # The actual full model cup in normalized marked coordinates -/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (Model.tameProjection p h) J : Subgroup (Model.Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The actual cup of arbitrary model characters is the normalized marked
plane plus the actual regular cup in the same chart and under the same trace.
Its mixed terms vanish by the constructed factorial and cyclotomic lifts. -/
theorem modelMarkedCup_eq_coordinates
    (hp : 2 < p) [Finite Δ] {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = Model.tameSection p h
      (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = Model.generator p h .wildZero)
    (hx₁ : x₁.val = Model.generator p h .wildOne)
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (Model.tameSection p h (s δ)) x₁))))
    (tr : continuousCohomologyZModPLifted p X 2 →ₗ[R] R)
    (hNorm : tr (continuousH1CupClassLifted (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1)
    (a c : H) :
    tr (continuousH1CupClassLifted a c) =
      (E a).2.1 * (E c).1 - (E a).1 * (E c).2.1 +
        tr (continuousH1CupClassLifted
          (E.symm (0, 0, (E a).2.2)) (E.symm (0, 0, (E c).2.2))) := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (markedPreimage (Model.tameProjection p h) J).toOpenSubgroup.isClosed.isCompact
  let cup := continuousH1CupProductLifted (p := p) (G := X)
  let B : LinearMap.BilinForm R H :=
    { toFun := fun x => tr.comp (cup x)
      map_add' := fun x y => by
        ext z
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun t x => by
        ext z
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hAlt : B.IsAlt := by
    intro x
    change tr (continuousH1CupProductLifted (p := p) (G := X) x x) = 0
    rw [modPCharacter_selfCup_eq_zero (ne_of_gt hp), map_zero]
  have hUnramified (v : Δ → R) : B (E.symm (1, 0, 0)) (E.symm (0, 0, v)) = 0 :=
    (congrArg tr (Model.markedUnramified_regularCup_eq_zero p h J hp hM m hJ
      s hs u x₀ x₁ E hu hx₀ hx₁ hEval v)).trans tr.map_zero
  have hCyclotomic (v : Δ → R) : B (E.symm (0, 1, 0)) (E.symm (0, 0, v)) = 0 :=
    (congrArg tr (Model.markedCyclotomic_regularCup_eq_zero p h J hp s hs χ hχσ hχτ hh
      u x₀ x₁ (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m)
      hu hx₀ hx₁ E hEval v)).trans tr.map_zero
  exact markedProductBilinearForm_eq E B hAlt hNorm hUnramified hCyclotomic a c

end JannsenWingberg.Arithmetic


namespace JannsenWingberg.Arithmetic

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => FiniteExtensionModel.tameProjection p f n depth g β a b hf
local notation "X" => (markedPreimage π J :
  Subgroup (FiniteExtensionModel.Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- At the original prime-power coefficient and in the supplied full model
chart, the actual cup is the normalized marked plane plus its regular part.
Both mixed terms are zero by lifts for the original ordered presentation. -/
theorem integral_modelMarkedCup_eq_coordinates
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = FiniteExtensionModel.tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = FiniteExtensionModel.generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (FiniteExtensionModel.tameSection p f n depth g β a b
          (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (hNorm : tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1)
    (v w : H) :
    tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) v w) =
      (E v).2.1 * (E w).1 - (E v).1 * (E w).2.1 +
        tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
          (E.symm (0, 0, (E v).2.2)) (E.symm (0, 0, (E w).2.2))) := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp
    (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
  let cup := continuousH1CupProductLifted (p := p ^ depth) (G := X)
  let B : LinearMap.BilinForm R H :=
    { toFun := fun z => tr.comp (cup z)
      map_add' := fun y z => by
        ext t
        simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      map_smul' := fun c z => by
        ext t
        simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hOdd : Odd (p ^ depth) :=
    ((Fact.out : p.Prime).odd_of_ne_two (ne_of_gt hp)).pow
  have hAlt : B.IsAlt := by
    intro z
    change tr (continuousH1CupProductLifted (p := p ^ depth) (G := X) z z) = 0
    rw [integralCharacter_selfCup_eq_zero hOdd, map_zero]
  have hUnramified (A : Fin n → Δ → R) :
      B (E.symm (1, 0, 0)) (E.symm (0, 0, A)) = 0 :=
    (congrArg tr (FiniteExtensionModel.integral_markedUnramified_regularCup_eq_zero
      p f n depth hf g β a b J hp hM m hJ reps hReps u x hu hx E hEval A)).trans tr.map_zero
  have hCyclotomic (A : Fin n → Δ → R) :
      B (E.symm (0, 1, 0)) (E.symm (0, 0, A)) = 0 :=
    (congrArg tr (FiniteExtensionModel.integral_markedCyclotomic_regularCup_eq_zero
      p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ u x
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m)
      hu hx E hEval A)).trans tr.map_zero
  exact markedProductBilinearForm_eq E B hAlt hNorm hUnramified hCyclotomic v w

/-- The cyclotomic coordinate in the same full chart is evaluation-dual to
its original marked Frobenius under the supplied normalized trace. -/
theorem integral_modelMarkedCup_eq_markedEvaluation
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = FiniteExtensionModel.tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = FiniteExtensionModel.generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (FiniteExtensionModel.tameSection p f n depth g β a b
          (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R)
    (hNorm : tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (1, 0, 0)) (E.symm (0, 1, 0))) = -1)
    (c : H) :
    tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (0, 1, 0)) c) = c (Additive.ofMul u) := by
  have hZero : E.symm (0, 0, (0 : Fin n → Δ → R)) = 0 := map_zero E.symm
  have hCupZero (z : H) :
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) 0 z) = 0 := by
    change tr (continuousH1CupProductLifted (p := p ^ depth) (G := X) 0 z) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  calc
    tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (0, 1, 0)) c) =
        1 * (E c).1 - 0 * (E c).2.1 +
          tr (continuousH1CupClassLifted (p := p ^ depth) (G := X)
            (E.symm (0, 0, 0)) (E.symm (0, 0, (E c).2.2))) := by
      simpa only [E.apply_symm_apply] using integral_modelMarkedCup_eq_coordinates
        p f n depth hf g β a b J hp hM m hJ reps hReps χ hχσ hχτ hβ
          u x hu hx E hEval tr hNorm (E.symm (0, 1, 0)) c
    _ = (E c).1 := by
      rw [one_mul, zero_mul, sub_zero, hZero, hCupZero, add_zero]
    _ = c (Additive.ofMul u) := congrArg Prod.fst (hEval c)

end JannsenWingberg.Arithmetic
