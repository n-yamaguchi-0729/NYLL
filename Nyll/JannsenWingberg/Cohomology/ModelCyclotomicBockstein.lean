/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicCharacter
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
import Nyll.ValuedFieldTheory.LocalField.Padic.ReductionCompatibility

/-! # The neutral cyclotomic character of the model -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP LocalFieldTheory.DiscreteValuationField

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The marked cyclotomic wild character has zero ordinary Bockstein. -/
theorem exists_cofinal_cyclotomic_character_bockstein_eq_zero
    (κ : TamePresentation.Carrier p →ₜ* Δ) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (κ (TamePresentation.sigma p)) = 1)
    (hχτ : χ (κ (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1) :
    let K := (κ.comp (tameProjection p h)).toMonoidHom.ker
    letI : CompactSpace K := isCompact_iff_compactSpace.mp
      (ProCGroups.ContinuousMonoidHom.isClosed_ker (κ.comp (tameProjection p h))).isCompact
    ∃ (a : ContinuousH1ZMod (p := p) (G := K)) (x₀ x₁ : K),
      x₀.val = generator p h .wildZero ∧ x₁.val = generator p h .wildOne ∧
      a (Additive.ofMul x₀) = 1 ∧ a (Additive.ofMul x₁) = 0 ∧
      (∀ (t : TamePresentation.Carrier p) (x : K),
        a (Additive.ofMul (MulAut.conjNormal (tameSection p h t) x)) =
          PadicInt.toZMod (↑(χ (κ t)) : ℤ_[p]) * a (Additive.ofMul x)) ∧
      (∀ (t : TamePresentation.Carrier p) (x : K), (x : Carrier p h) = tameSection p h t →
        a (Additive.ofMul x) = 0) ∧ modPBockstein p a = 0 := by
  intro K
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    (ProCGroups.ContinuousMonoidHom.isClosed_ker (κ.comp (tameProjection p h))).isCompact
  obtain ⟨c, x₀, x₁, h₀, h₁, hc₀, hc₁, hequiv, htame⟩ :=
    exists_cofinal_cyclotomic_character_mod_pow p h 2 κ χ hχσ hχτ hh
  let b := h1OfCharacter c
  let red : ZMod (p ^ 2) →ₜ+ ZMod p :=
    ⟨(modPSquareReduction p).toAddMonoidHom, continuous_of_discreteTopology⟩
  let a := red.comp b
  have ha (x : K) : a (Additive.ofMul x) = modPSquareReduction p (c x).toAdd := rfl
  refine ⟨a, x₀, x₁, h₀, h₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha, hc₀, map_one]
  · rw [ha, hc₁, map_zero]
  · intro t x
    rw [ha, ha, hequiv, map_mul]
    apply congrArg (· * modPSquareReduction p (c x).toAdd)
    exact DFunLike.congr_fun (toZMod_comp_toZModPow p 1) _
  · intro t x hx
    rw [ha, htame t x hx]
    change modPSquareReduction p 0 = 0
    exact map_zero _
  · exact (exists_modPSquare_characterLift_iff_bockstein_eq_zero p a).mp ⟨b, fun _ => rfl⟩

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP

/-- A cyclotomic character on the full presentation is the reduction of one
actual square-coefficient character. It has zero integral Bockstein and keeps
the original tame action, tame section, and all marked wild generators. -/
theorem exists_cofinal_cyclotomic_character_integralBockstein_eq_zero
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n depth s : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    {Δ : Type*} [Group Δ] [Finite Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    (κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ) (χ : Δ →* (ZMod (p ^ (s * 2)))ˣ)
    (hχσ : (χ (κ (TamePresentation.sigma (p ^ f))) : ZMod (p ^ (s * 2))) =
      PadicInt.toZModPow (s * 2) (g : ℤ_[p]))
    (hχτ : χ (κ (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow (s * 2)
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (κ (TamePresentation.tau (p ^ f))))⁻¹) : ZMod (p ^ (s * 2))) ^ j) :
    let K := (κ.comp (tameProjection p f n depth g β a b hf)).toMonoidHom.ker
    let Q : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
    let square : ZMod (p ^ (s * 2)) →+* ZMod ((p ^ s) ^ 2) :=
      ZMod.castHom (pow_mul p s 2).symm.dvd (ZMod ((p ^ s) ^ 2))
    let red : ZMod (p ^ (s * 2)) →+* ZMod (p ^ s) :=
      (integralSquareReduction Q).comp square
    let : CompactSpace K := isCompact_iff_compactSpace.mp
      (ProCGroups.ContinuousMonoidHom.isClosed_ker
        (κ.comp (tameProjection p f n depth g β a b hf))).isCompact
    ∃ (z : ContinuousH1ZMod (p := (p ^ s) ^ 2) (G := K))
      (w : ContinuousH1ZMod (p := p ^ s) (G := K)) (x : Fin (n + 1) → K),
      (∀ y, integralSquareReduction Q (z y) = w y) ∧
      (∀ i, (x i).val = generator p f n depth g β a b (Sum.inr i)) ∧
      w (Additive.ofMul (x 0)) = 1 ∧
      (∀ i : Fin n, w (Additive.ofMul (x i.succ)) = 0) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (y : K),
        w (Additive.ofMul (MulAut.conjNormal (tameSection p f n depth g β a b t) y)) =
          red (χ (κ t) : ZMod (p ^ (s * 2))) * w (Additive.ofMul y)) ∧
      (∀ (t : TamePresentation.Carrier (p ^ f)) (y : K),
        y.val = tameSection p f n depth g β a b t → w (Additive.ofMul y) = 0) ∧
      integralBockstein Q w = 0 := by
  intro K Q square red instCompact
  obtain ⟨c, x, hx, hc₀, hcV, hcAction, hcTame⟩ :=
    exists_cofinal_cyclotomic_character_mod_pow p hp f n depth (s * 2) hf
      g β a b κ χ hχσ hχτ hβ
  let cH : Additive K →ₜ+ ZMod (p ^ (s * 2)) := h1OfCharacter c
  let squareCts : ZMod (p ^ (s * 2)) →ₜ+ ZMod ((p ^ s) ^ 2) :=
    ⟨square.toAddMonoidHom, continuous_of_discreteTopology⟩
  let redCts : ZMod (p ^ (s * 2)) →ₜ+ ZMod (p ^ s) :=
    ⟨red.toAddMonoidHom, continuous_of_discreteTopology⟩
  let z := squareCts.comp cH
  let w := redCts.comp cH
  have hReduction (y : Additive K) : integralSquareReduction Q (z y) = w y := rfl
  have hValue (y : K) : w (Additive.ofMul y) = red (c y).toAdd := rfl
  refine ⟨z, w, x, hReduction, hx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hValue, hc₀, map_one]
  · intro i
    rw [hValue, hcV, map_zero]
  · intro t y
    rw [hValue, hValue, hcAction, map_mul]
  · intro t y hy
    rw [hValue, hcTame t y hy]
    exact map_zero red
  · exact (exists_integralSquare_characterLift_iff_bockstein_eq_zero Q w).mp ⟨z, hReduction⟩

end JannsenWingberg.FiniteExtensionModel
