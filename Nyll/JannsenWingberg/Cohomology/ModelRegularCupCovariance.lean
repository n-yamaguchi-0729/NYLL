/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularMarkedCup
public import Nyll.JannsenWingberg.Cohomology.ModelRegularCupTrace
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
import Nyll.JannsenWingberg.Cohomology.ModelCohomology

/-! # Finite tame covariance of the actual marked regular cup -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFormation ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p h
local notation "X" => markedPreimage π J
local notation "H" => ContinuousH1ZMod (p := p) (G := X)

local instance instMarkedRegularCovarianceTopologicalGroup
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : A →ₜ* B) (K : OpenNormalSubgroup B) :
    IsTopologicalGroup (markedPreimage v K) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v K : Subgroup A)))

/-- Left translation of the marked regular profiles scales the actual cup class
by the inverse cyclotomic character, before any choice of scalar trace. -/
theorem modelRegularCup_leftTranslate (hp : 2 < p) [Finite Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)))) :
    let C := ZMod.ringEquivCongr (pow_one p)
    let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    let r (a : Δ → ZMod p) := E.symm (0, 0, a)
    ∀ (g : Δ) (x y : Δ → ZMod p),
      continuousH1CupClassLifted (r (fun z => x (g⁻¹ * z))) (r (fun z => y (g⁻¹ * z))) =
        C (↑((χ₀ g)⁻¹) : ZMod (p ^ 1)) • continuousH1CupClassLifted (r x) (r y) := by
  classical
  intro C χ₀ r
  let : Fintype Δ := Fintype.ofFinite Δ
  let : DiscreteTopology Δ := inferInstance
  let lift (a : Δ → ZMod p) : Δ → ZMod (p ^ 1) := fun z => C.symm (a z)
  let red (a : Δ → ZMod (p ^ 1)) : Δ → ZMod p := fun z => C (a z)
  have hRed (a : Δ → ZMod p) : red (lift a) = a := funext fun _ => C.apply_symm_apply _
  let q := quotientProj J
  let σ := q (TamePresentation.sigma p)
  let τ := q (TamePresentation.tau p)
  let e := Nat.card (Subgroup.zpowers (profinitePower τ π₂) ⊔
    Subgroup.zpowers (profinitePower σ π₂) : Subgroup Δ)
  let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id Δ) σ τ e
  obtain ⟨tr, htr, hCup⟩ := exists_modelRegularCupTrace_on_markedCoordinateSlice p h J hp
    s hs χ hχσ hχτ hh u x₀ x₁ t₀ hu hx₀ hx₁ E hEval
  have hTrace (x y : Δ → ZMod p) : tr (continuousH1CupClassLifted (r x) (r y)) =
      C (modelCharacterTrace χ₀
        (fun z => lift x z * Y (lift y) z - lift y z * Y (lift x) z)) := by
    have hc := hCup (lift x) (lift y)
    change tr (continuousH1CupClassLifted (r (red (lift x))) (r (red (lift y)))) = _ at hc
    rw [hRed x, hRed y] at hc
    exact hc
  intro g x y
  have hY (a : Δ → ZMod (p ^ 1)) (z : Δ) :
      Y (fun t => a (g⁻¹ * t)) z = Y a (g⁻¹ * z) :=
    wildAuxiliaryRegularProfile_leftTranslate p h (MonoidHom.id Δ) σ τ e a g⁻¹ z
  have hDet : (fun z => lift (fun t => x (g⁻¹ * t)) z *
        Y (lift (fun t => y (g⁻¹ * t))) z -
        lift (fun t => y (g⁻¹ * t)) z * Y (lift (fun t => x (g⁻¹ * t))) z) =
      fun z => lift x (g⁻¹ * z) * Y (lift y) (g⁻¹ * z) -
        lift y (g⁻¹ * z) * Y (lift x) (g⁻¹ * z) := by
    funext z
    change lift x (g⁻¹ * z) * Y (fun t => lift y (g⁻¹ * t)) z -
      lift y (g⁻¹ * z) * Y (fun t => lift x (g⁻¹ * t)) z = _
    rw [hY, hY]
  apply htr
  rw [map_smul, hTrace, hTrace, hDet]
  simpa only [map_mul, smul_eq_mul] using congrArg C
    (modelCharacterTrace_leftTranslation χ₀ g
      (fun z => lift x z * Y (lift y) z - lift y z * Y (lift x) z))

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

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
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- Left translation of all regular profiles scales their actual integral
cup class by the inverse cyclotomic character. The proof keeps the same marked
chart and the original four-term auxiliary word in both degree parities. -/
theorem integral_modelRegularCup_leftTranslate (hp : 2 < p) [Finite Δ]
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ t : T, PadicInt.toZModPow depth (β t : ℤ_[p]) =
      (↑((χ (quotientProj J t))⁻¹) : R))
    (u : X) (x : Fin (n + 1) → X) (t₀ : T)
    (hu : u.val = tameSection p f n depth g β a b t₀)
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ))))) :
    let r (A : Fin n → Δ → R) : H := E.symm (0, 0, A)
    ∀ (γ : Δ) (A B : Fin n → Δ → R),
      continuousH1CupClassLifted (p := p ^ depth) (G := X)
        (r (fun i z => A i (γ⁻¹ * z))) (r (fun i z => B i (γ⁻¹ * z))) =
          (↑((χ γ)⁻¹) : R) •
            continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r B) := by
  classical
  intro r γ A B
  let : Fintype Δ := Fintype.ofFinite Δ
  let q := quotientProj J
  let σ₂ := profinitePower (q (TamePresentation.sigma (p ^ f))) π₂
  let τ₂ := profinitePower (q (TamePresentation.tau (p ^ f))) π₂
  let U₁ := τ₂ ^ (p + 1)
  let V₁ := σ₂ * τ₂ ^ a
  let W₁ := σ₂ * τ₂ ^ b
  let Z₁ := τ₂ ^ ((p + 1) / 2)
  let N := Nat.card (Subgroup.zpowers τ₂ ⊔ Subgroup.zpowers σ₂ : Subgroup Δ) * (p - 1)
  let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) :=
    characterRightTranslationAction.comp (MonoidHom.id Δ)
  let P (t : Δ) (z : Δ → R) :=
    weightedInertiaAverage ρ (↑((χ t)⁻¹) : R) (t ^ 2) N (N : R)⁻¹ z
  let Y (z : Δ → R) :=
    ρ U₁ z + ρ V₁ (P U₁ z) + ρ W₁ (P V₁ (P U₁ z)) + ρ Z₁ (P V₁ (P U₁ z))
  let pad (A : Fin n → Δ → R) (i : ℕ) : Δ → R :=
    if hi : i < n + 1 then Fin.cases 0 A ⟨i, hi⟩ else 0
  let det (A B : Fin n → Δ → R) (i j : ℕ) (z : Δ) :=
    pad A i z * pad B j z - pad B i z * pad A j z
  let C (A B : Fin n → Δ → R) (z : Δ) :=
    if n % 2 = 0 then
      ((List.range (n / 2)).map (fun j => det A B (2 * j + 1) (2 * j + 2) z)).sum
    else
      pad A 1 z * Y (pad B 1) z - pad B 1 z * Y (pad A 1) z +
        ((List.range ((n - 1) / 2)).map (fun j => det A B (2 * j + 2) (2 * j + 3) z)).sum
  obtain ⟨tr, htr, hCup⟩ := exists_integral_modelRegularCupTrace_on_markedCoordinateSlice
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ u x t₀ hu hx E hEval
  have hTrace (A B : Fin n → Δ → R) :
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r B)) =
        modelCharacterTrace χ (C A B) := hCup A B
  have hShift (t : Δ) (v : Δ → R) (z : Δ) :
      ρ t (fun y => v (γ⁻¹ * y)) z = ρ t v (γ⁻¹ * z) := by
    change v (γ⁻¹ * (z * t)) = v ((γ⁻¹ * z) * t)
    rw [mul_assoc]
  have hP (t : Δ) (v : Δ → R) :
      P t (fun z => v (γ⁻¹ * z)) = fun z => P t v (γ⁻¹ * z) := by
    funext z
    simp only [P, weightedInertiaAverage, Pi.smul_apply, Finset.sum_apply, hShift]
  have hY (v : Δ → R) (z : Δ) :
      Y (fun t => v (γ⁻¹ * t)) z = Y v (γ⁻¹ * z) := by
    simp only [Y, Pi.add_apply, hP, hShift]
  have hPad (A : Fin n → Δ → R) (i : ℕ) :
      pad (fun j z => A j (γ⁻¹ * z)) i = fun z => pad A i (γ⁻¹ * z) := by
    funext z
    by_cases hi : i < n + 1
    · simp only [pad, dite_eq_left hi]
      cases i <;> rfl
    · simp only [pad, dite_eq_right hi, Pi.zero_apply]
  have hC : C (fun i z => A i (γ⁻¹ * z)) (fun i z => B i (γ⁻¹ * z)) =
      fun z => C A B (γ⁻¹ * z) := by
    funext z
    simp only [C, det, hPad, hY]
  apply htr
  rw [map_smul, hTrace, hTrace, hC, smul_eq_mul]
  exact modelCharacterTrace_leftTranslation χ γ (C A B)

end JannsenWingberg.FiniteExtensionModel
