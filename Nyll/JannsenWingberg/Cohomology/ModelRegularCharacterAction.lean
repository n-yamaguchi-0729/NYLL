/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterExistence
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Presentation.ModelTame

/-! # The actual regular characters in a fixed marked model chart -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The regular slice of the same marked chart has its actual values on every
tame section element and every tame conjugate of either wild generator. The
character is identified with the constructed regular cocycle lift. -/
theorem modelRegularCharacter_values (hp : 2 < p)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (b : Δ → R) :
    (∀ (t : T) (x : X), x.val = tameSection p h t →
      E.symm (0, 0, b) (Additive.ofMul x) = 0) ∧
    (∀ (t : T) (x : X), x.val =
      tameSection p h t * generator p h .wildZero * (tameSection p h t)⁻¹ →
      E.symm (0, 0, b) (Additive.ofMul x) = 0) ∧
    (∀ (t : T) (x : X), x.val =
      tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
      E.symm (0, 0, b) (Additive.ofMul x) = b (quotientProj J t)) := by
  obtain ⟨a, ht, h₀, h₁, _⟩ := exists_cofinal_regular_cocycleLift p h J hp s hs b
  have hChart : E a = (0, 0, b) := by
    rw [hEval]
    apply Prod.ext (ht t₀ u hu)
    apply Prod.ext
    · apply h₀ 1 x₀
      simp only [map_one, one_mul, inv_one, mul_one]
      exact hx₀
    · funext δ
      have hx : (MulAut.conjNormal (tameSection p h (s δ)) x₁).val =
          tameSection p h (s δ) * generator p h .wildOne * (tameSection p h (s δ))⁻¹ := by
        rw [MulAut.conjNormal_apply, hx₁]
      exact (h₁ (s δ) (MulAut.conjNormal (tameSection p h (s δ)) x₁) hx).trans
        (congrArg b (hs δ))
  have ha : a = E.symm (0, 0, b) :=
    E.injective (hChart.trans (E.apply_symm_apply (0, 0, b)).symm)
  rw [← ha]
  exact ⟨ht, h₀, h₁⟩

/-- Pullback by inverse tame conjugation acts on the actual regular slice
by left translation of its profile in the same marked chart. -/
theorem modelRegularCharacter_sectionConjugation (hp : 2 < p)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (b : Δ → R) (g : Δ) :
    (sectionConjugationH1 p (tameProjection p h) (tameSection p h)
      (tameProjection_comp_tameSection p h) J.toSubgroup g) (E.symm (0, 0, b)) =
      E.symm (0, 0, fun δ => b (g⁻¹ * δ)) := by
  obtain ⟨ht, h₀, h₁⟩ :=
    modelRegularCharacter_values p h J hp s hs u x₀ x₁ t₀ hu hx₀ hx₁ E hEval b
  obtain ⟨t, rfl⟩ := ProCGroups.ProC.OpenNormalSubgroup.quotientProj_surjective J g
  have hAct (x : X) :
      ((sectionConjugationH1 p (tameProjection p h) (tameSection p h)
        (tameProjection_comp_tameSection p h) J.toSubgroup (quotientProj J t))
          (E.symm (0, 0, b))) (Additive.ofMul x) =
        E.symm (0, 0, b) (Additive.ofMul (MulAut.conjNormal (tameSection p h t⁻¹) x)) :=
    sectionConjugationH1_apply p (tameProjection p h) (tameSection p h)
      (tameProjection_comp_tameSection p h) J.toSubgroup t (E.symm (0, 0, b)) x
  apply E.injective
  refine (hEval _).trans (Eq.trans ?_ (E.apply_symm_apply _).symm)
  apply Prod.ext
  · apply (hAct u).trans
    apply ht (t⁻¹ * t₀ * t) (MulAut.conjNormal (tameSection p h t⁻¹) u)
    rw [MulAut.conjNormal_apply, hu]
    simp only [map_mul, map_inv, inv_inv]
  · apply Prod.ext
    · apply (hAct x₀).trans
      apply h₀ t⁻¹ (MulAut.conjNormal (tameSection p h t⁻¹) x₀)
      rw [MulAut.conjNormal_apply, hx₀]
    · funext δ
      apply (hAct (MulAut.conjNormal (tameSection p h (s δ)) x₁)).trans
      have hx : (MulAut.conjNormal (tameSection p h t⁻¹)
          (MulAut.conjNormal (tameSection p h (s δ)) x₁)).val =
          tameSection p h (t⁻¹ * s δ) * generator p h .wildOne *
            (tameSection p h (t⁻¹ * s δ))⁻¹ := by
        simp only [MulAut.conjNormal_apply, hx₁, map_mul, mul_inv_rev, mul_assoc]
      exact (h₁ (t⁻¹ * s δ) (MulAut.conjNormal (tameSection p h t⁻¹)
          (MulAut.conjNormal (tameSection p h (s δ)) x₁)) hx).trans
        (congrArg b (by rw [map_mul, map_inv, hs δ]))

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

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

/-- The scalar and every regular profile in the original integral marked
chart have the actual values furnished by the full relator character. In
particular all these characters vanish on the same tame section. -/
theorem integral_modelCharacter_values (hp : 2 < p) [Finite Δ]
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
    (c₀ : R) (v : Fin n → Δ → R) :
    (∀ (t : T) (z : X), z.val = sectionT t →
      E.symm (0, c₀, v) (Additive.ofMul z) = 0) ∧
    (∀ (t : T) (z : X), z.val =
      sectionT t * generator p f n depth g β a b (.inr 0) * (sectionT t)⁻¹ →
      E.symm (0, c₀, v) (Additive.ofMul z) = c₀ * (χ (quotientProj J t) : R)) ∧
    ∀ (i : Fin n) (t : T) (z : X), z.val =
      sectionT t * generator p f n depth g β a b (.inr i.succ) * (sectionT t)⁻¹ →
      E.symm (0, c₀, v) (Additive.ofMul z) = v i (quotientProj J t) := by
  let κ := quotientProj J
  let K := (κ.comp π).toMonoidHom.ker
  obtain ⟨c, y, hy, h₀, hV, hTame⟩ := exists_cofinal_integral_character
    p hp f n depth hf g β a b κ χ hχσ hχτ hβ c₀ v
  let inclusion : X →ₜ* K :=
    { toFun := fun z => ⟨z.val, MonoidHom.mem_ker.mpr (quotientProj_eq_one_iff.mpr z.property)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _ }
  let cH : H := h1OfCharacter (c.comp inclusion)
  have ht (t : T) (z : X) (hz : z.val = sectionT t) : cH (Additive.ofMul z) = 0 :=
    hTame (inclusion z) ⟨t, hz⟩
  have hZero (t : T) (z : X)
      (hz : z.val = sectionT t * generator p f n depth g β a b (.inr 0) *
        (sectionT t)⁻¹) : cH (Additive.ofMul z) = c₀ * (χ (κ t) : R) := by
    have hIdent : inclusion z = MulAut.conjNormal (sectionT t) (y 0) := by
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, hy]
      exact hz
    change (c (inclusion z)).toAdd = c₀ * (χ (κ t) : R)
    rw [hIdent]
    exact h₀ t
  have hRegular (i : Fin n) (t : T) (z : X)
      (hz : z.val = sectionT t * generator p f n depth g β a b (.inr i.succ) *
        (sectionT t)⁻¹) : cH (Additive.ofMul z) = v i (κ t) := by
    have hIdent : inclusion z = MulAut.conjNormal (sectionT t) (y i.succ) := by
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, hy]
      exact hz
    change (c (inclusion z)).toAdd = v i (κ t)
    rw [hIdent]
    exact hV i t
  have hChart : E cH = (0, c₀, v) := by
    rw [hEval]
    apply Prod.ext (ht t₀ u hu)
    apply Prod.ext
    · have hz := hZero 1 (x 0) (by
        simpa only [map_one, one_mul, inv_one, mul_one] using hx 0)
      simpa only [map_one, Units.val_one, mul_one] using hz
    · funext i δ
      have hz : (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)).val =
          sectionT (reps δ) * generator p f n depth g β a b (.inr i.succ) *
            (sectionT (reps δ))⁻¹ := by
        rw [MulAut.conjNormal_apply, hx]
      exact (hRegular i (reps δ) (MulAut.conjNormal (sectionT (reps δ)) (x i.succ)) hz).trans
        (congrArg (v i) (hReps δ))
  have hIdent : cH = E.symm (0, c₀, v) :=
    E.injective (hChart.trans (E.apply_symm_apply _).symm)
  rw [← hIdent]
  exact ⟨ht, hZero, hRegular⟩

/-- The same full-model character slice transforms under inverse section
conjugation by the inverse cyclotomic scalar and left translation on each of
its original `Fin n` regular profiles. -/
theorem integral_modelCharacter_sectionConjugation (hp : 2 < p) [Finite Δ]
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
    (c₀ : R) (v : Fin n → Δ → R) (γ : Δ) :
    (sectionConjugationH1 (p ^ depth) π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup γ)
        (E.symm (0, c₀, v)) =
      E.symm (0, (↑((χ γ)⁻¹) : R) * c₀, fun i δ => v i (γ⁻¹ * δ)) := by
  obtain ⟨ht, h₀, hRegular⟩ := integral_modelCharacter_values
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ u x t₀ hu hx E hEval c₀ v
  obtain ⟨t, rfl⟩ := OpenNormalSubgroup.quotientProj_surjective J γ
  have hAct (z : X) :
      ((sectionConjugationH1 (p ^ depth) π sectionT
        (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup
          (quotientProj J t)) (E.symm (0, c₀, v))) (Additive.ofMul z) =
        E.symm (0, c₀, v) (Additive.ofMul (MulAut.conjNormal (sectionT t⁻¹) z)) :=
    sectionConjugationH1_apply (p ^ depth) π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup t
        (E.symm (0, c₀, v)) z
  apply E.injective
  refine (hEval _).trans (Eq.trans ?_ (E.apply_symm_apply _).symm)
  apply Prod.ext
  · apply (hAct u).trans
    apply ht (t⁻¹ * t₀ * t) (MulAut.conjNormal (sectionT t⁻¹) u)
    rw [MulAut.conjNormal_apply, hu]
    simp only [map_mul, map_inv, inv_inv]
  · apply Prod.ext
    · apply (hAct (x 0)).trans
      have hz : (MulAut.conjNormal (sectionT t⁻¹) (x 0)).val =
          sectionT t⁻¹ * generator p f n depth g β a b (.inr 0) * (sectionT t⁻¹)⁻¹ := by
        rw [MulAut.conjNormal_apply, hx]
      apply (h₀ t⁻¹ (MulAut.conjNormal (sectionT t⁻¹) (x 0)) hz).trans
      rw [map_inv, map_inv, mul_comm]
    · funext i δ
      apply (hAct (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))).trans
      have hz : (MulAut.conjNormal (sectionT t⁻¹)
          (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))).val =
          sectionT (t⁻¹ * reps δ) * generator p f n depth g β a b (.inr i.succ) *
            (sectionT (t⁻¹ * reps δ))⁻¹ := by
        simp only [MulAut.conjNormal_apply, hx, map_mul, mul_inv_rev, mul_assoc]
      exact (hRegular i (t⁻¹ * reps δ) (MulAut.conjNormal (sectionT t⁻¹)
          (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))) hz).trans
        (congrArg (v i) (by rw [map_mul, map_inv, hReps δ]))

end JannsenWingberg.FiniteExtensionModel
