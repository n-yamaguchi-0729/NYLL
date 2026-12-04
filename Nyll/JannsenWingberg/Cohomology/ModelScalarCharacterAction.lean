/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelRegularCharacterAction
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # The actual scalar characters in the fixed marked model chart -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The specified cyclotomic coordinate of the actual marked chart transforms
under the original tame-section conjugation by the reduced cyclotomic scalar.
It is identified with the character constructed from the model relator. -/
theorem markedCyclotomicCharacter_tame_conj [Finite Δ]
    (s : Δ → T) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (t : T) (x : X) :
    E.symm (0, 1, 0) (Additive.ofMul (MulAut.conjNormal (tameSection p h t) x)) =
      PadicInt.toZMod (↑(χ (quotientProj J t)) : ℤ_[p]) *
        E.symm (0, 1, 0) (Additive.ofMul x) := by
  let κ := quotientProj J
  have hX : X = (κ.comp (tameProjection p h)).toMonoidHom.ker := by
    ext y
    change tameProjection p h y ∈ (J : Subgroup T) ↔ κ (tameProjection p h y) = 1
    exact quotientProj_eq_one_iff.symm
  have hFaces := exists_cofinal_cyclotomic_character_bockstein_eq_zero p h κ χ hχσ hχτ hh
  dsimp only at hFaces
  obtain ⟨aK, y₀, y₁, hy₀, hy₁, ha₀, ha₁, hConj, hTame, _⟩ := hFaces
  let K := (κ.comp (tameProjection p h)).toMonoidHom.ker
  let q : X →ₜ* K :=
    ⟨(MulEquiv.subgroupCongr hX).toMonoidHom, continuous_subtype_val.subtype_mk _⟩
  let qAdd : Additive X →ₜ+ Additive K := ⟨q.toMonoidHom.toAdditive, q.continuous_toFun⟩
  let a : H := aK.comp qAdd
  have h₀ : q x₀ = y₀ := Subtype.ext (hx₀.trans hy₀.symm)
  have h₁ : q x₁ = y₁ := Subtype.ext (hx₁.trans hy₁.symm)
  have haZero : a (Additive.ofMul x₀) = 1 := by
    change aK (Additive.ofMul (q x₀)) = 1
    rw [h₀]
    exact ha₀
  have haOne : a (Additive.ofMul x₁) = 0 := by
    change aK (Additive.ofMul (q x₁)) = 0
    rw [h₁]
    exact ha₁
  have hCov (v : T) (y : X) :
      a (Additive.ofMul (MulAut.conjNormal (tameSection p h v) y)) =
        PadicInt.toZMod (↑(χ (κ v)) : ℤ_[p]) * a (Additive.ofMul y) := by
    have hq : q (MulAut.conjNormal (tameSection p h v) y) =
        MulAut.conjNormal (tameSection p h v) (q y) := Subtype.ext rfl
    change aK (Additive.ofMul (q (MulAut.conjNormal (tameSection p h v) y))) =
      PadicInt.toZMod (↑(χ (κ v)) : ℤ_[p]) * aK (Additive.ofMul (q y))
    rw [hq]
    exact hConj v (q y)
  have hRegular (δ : Δ) :
      a (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = 0 := by
    rw [hCov, haOne, mul_zero]
  have hA : E a = (0, 1, 0) := by
    rw [hEval]
    exact Prod.ext (hTame t₀ (q u) hu) (Prod.ext haZero (funext hRegular))
  have hIdent : a = E.symm (0, 1, 0) :=
    E.injective (hA.trans (E.apply_symm_apply _).symm)
  rw [← hIdent]
  exact hCov t x

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ClassFormation
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "sectionT" => tameSection p f n depth g β a b
local notation "X" => (markedPreimage π J : Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The distinguished scalar character in the same full integral chart has
the prescribed cyclotomic eigenvalue for the original section conjugation.
The value is inherited from the character of the original full relator. -/
theorem integral_markedCyclotomicCharacter_tame_conj (hp : 2 < p) [Finite Δ]
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j)
    (u : X) (x : Fin (n + 1) → X) (t₀ : T)
    (hu : u.val = sectionT t₀)
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)))))
    (t : T) (z : X) :
    E.symm (0, 1, 0) (Additive.ofMul (MulAut.conjNormal (sectionT t) z)) =
      (χ (quotientProj J t) : R) * E.symm (0, 1, 0) (Additive.ofMul z) := by
  let w := E.symm (0, 1, 0)
  let ρ := sectionConjugationH1 (p ^ depth) π sectionT
    (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup
  have hCharacter := integral_modelCharacter_sectionConjugation
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ
      u x t₀ hu hx E hEval 1 0 (quotientProj J t⁻¹)
  have hScalar : (↑((χ (quotientProj J t⁻¹))⁻¹) : R) =
      (χ (quotientProj J t) : R) := by
    rw [map_inv, map_inv, inv_inv]
  have hChart : E.symm (0, (↑((χ (quotientProj J t⁻¹))⁻¹) : R) * 1,
      fun i δ => (0 : Fin n → Δ → R) i ((quotientProj J t⁻¹)⁻¹ * δ)) =
        (χ (quotientProj J t) : R) • w := by
    apply E.injective
    rw [E.apply_symm_apply, map_smul, E.apply_symm_apply, hScalar]
    ext i δ <;> simp only [Prod.smul_mk, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, mul_one, mul_zero]
  have hPull : (ρ (quotientProj J t⁻¹) w) (Additive.ofMul z) =
      w (Additive.ofMul (MulAut.conjNormal (sectionT t) z)) := by
    have h := sectionConjugationH1_apply (p ^ depth) π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup t⁻¹ w z
    rw [inv_inv] at h
    change (ρ (quotientProj J t⁻¹) w) (Additive.ofMul z) = _ at h
    exact h
  let ev : H →ₗ[R] R :=
    ({ toFun := fun c : H => c (Additive.ofMul z)
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : H →+ R).toZModLinearMap (p ^ depth)
  have hValue := congrArg (fun c : H => c (Additive.ofMul z)) (hCharacter.trans hChart)
  exact (hPull.symm.trans hValue).trans (ev.map_smul _ _)

end JannsenWingberg.FiniteExtensionModel
