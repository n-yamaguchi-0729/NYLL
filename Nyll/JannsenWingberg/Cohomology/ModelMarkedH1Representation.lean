/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelScalarCharacterAction
public import Nyll.JannsenWingberg.Cohomology.ModelUnramifiedCharacterAction
public import Nyll.JannsenWingberg.Cohomology.ModelRegularCharacterAction
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-! # The full marked model character representation in its fixed chart -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)
open scoped MonoidAlgebra

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The original marked evaluation chart gives the full equivariant product
of its unramified line, inverse cyclotomic line and regular summand. The
equivalence retains exactly that chart and the original section action. -/
theorem exists_modelMarkedH1Representation (hp : 2 < p) [Finite Δ]
    {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h
      (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)))) :
    let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
    let ρ : Representation R Δ H :=
      sectionConjugationH1 p (tameProjection p h) (tameSection p h)
      (tameProjection_comp_tameSection p h) J.toSubgroup
    ∀ τ : Representation R Δ R,
      (∀ g z, τ g z = (↑((χR g)⁻¹) : R) * z) →
      ∃ e : (((Representation.trivial R Δ R).prod τ).prod
        (Representation.leftRegular R Δ)).Equiv ρ,
        ∀ x, e x = E.symm (x.1.1, x.1.2, fun δ => x.2.coeff δ) := by
  classical
  intro χR ρ τ hτ
  let : Fintype Δ := Fintype.ofFinite Δ
  let ν := E.symm (1, 0, 0)
  let w := E.symm (0, 1, 0)
  let t₀ := TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m
  have hν (g : Δ) : ρ g ν = ν := by
    obtain ⟨t, rfl⟩ := quotientProj_surjective J g
    apply ContinuousAddMonoidHom.ext
    intro x
    have hAct := sectionConjugationH1_apply p (tameProjection p h) (tameSection p h)
      (tameProjection_comp_tameSection p h) J.toSubgroup t ν x.toMul
    exact hAct.trans
      (markedUnramifiedCharacter_tame_conj p h J hM m hJ s u x₀ x₁ E
        hu hx₀ hx₁ hEval t⁻¹ x.toMul)
  have hw (g : Δ) : ρ g w = (↑((χR g)⁻¹) : R) • w := by
    obtain ⟨t, rfl⟩ := quotientProj_surjective J g
    apply ContinuousAddMonoidHom.ext
    intro x
    have hAct := sectionConjugationH1_apply p (tameProjection p h) (tameSection p h)
      (tameProjection_comp_tameSection p h) J.toSubgroup t w x.toMul
    apply hAct.trans
    let ev : H →ₗ[R] R :=
      ({ toFun := fun c : H => c x
         map_zero' := rfl
         map_add' := fun _ _ => rfl } : H →+ R).toZModLinearMap p
    have hsmul : (((↑((χR (quotientProj J t))⁻¹) : R) • w) x) =
        (↑((χR (quotientProj J t))⁻¹) : R) * w x := ev.map_smul _ _
    have hValue := markedCyclotomicCharacter_tame_conj p h J s χ hχσ hχτ hh
      u x₀ x₁ t₀ hu hx₀ hx₁ E hEval t⁻¹ x.toMul
    have hScalar : PadicInt.toZMod (↑(χ (quotientProj J t⁻¹)) : ℤ_[p]) =
        (↑((χR (quotientProj J t))⁻¹) : R) := by
      change ((Units.map PadicInt.toZMod.toMonoidHom (χ (quotientProj J t⁻¹))) : R) = _
      rw [map_inv (quotientProj J), map_inv χ, map_inv]
      rfl
    exact (hValue.trans (congrArg (fun a : R => a * w x) hScalar)).trans hsmul.symm
  have hReg (g : Δ) (b : Δ → R) :
      ρ g (E.symm (0, 0, b)) = E.symm (0, 0, fun δ => b (g⁻¹ * δ)) :=
    modelRegularCharacter_sectionConjugation p h J hp s hs u x₀ x₁ t₀ hu hx₀ hx₁ E hEval b g
  have hDecomp (a b : R) (v : Δ → R) :
      E.symm (a, b, v) = a • ν + b • w + E.symm (0, 0, v) := by
    apply E.injective
    rw [E.apply_symm_apply, map_add, map_add, map_smul, map_smul]
    change (a, b, v) = a • E (E.symm (1, 0, 0)) + b • E (E.symm (0, 1, 0)) +
      E (E.symm (0, 0, v))
    rw [E.apply_symm_apply, E.apply_symm_apply, E.apply_symm_apply]
    ext δ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply,
      Pi.zero_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  let c : R[Δ] ≃ₗ[R] (Δ → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R Δ)
  let d : ((R × R) × R[Δ]) ≃ₗ[R] (R × R × (Δ → R)) :=
    ((LinearEquiv.refl R (R × R)).prodCongr c).trans (LinearEquiv.prodAssoc R R R (Δ → R))
  let e₀ := d.trans E.symm
  have he₀ (x : (R × R) × R[Δ]) :
      e₀ x = E.symm (x.1.1, x.1.2, fun δ => x.2.coeff δ) := rfl
  let e : (((Representation.trivial R Δ R).prod τ).prod
      (Representation.leftRegular R Δ)).Equiv ρ :=
    Representation.Equiv.mk e₀ fun g => LinearMap.ext fun x => by
      change E.symm (x.1.1, τ g x.1.2,
        fun δ => (Representation.leftRegular R Δ g x.2).coeff δ) = ρ g (e₀ x)
      rw [he₀, hτ]
      simp only [Representation.coeff_ofMulAction, smul_eq_mul]
      rw [hDecomp x.1.1 ((↑((χR g)⁻¹) : R) * x.1.2)
          (fun δ => x.2.coeff (g⁻¹ * δ)),
        hDecomp x.1.1 x.1.2 (fun δ => x.2.coeff δ), map_add, map_add,
        map_smul, map_smul, hν, hw, hReg, smul_smul,
        mul_comm (↑((χR g)⁻¹) : R)]
  exact ⟨e, he₀⟩

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)
open scoped MonoidAlgebra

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

/-- The same full-model integral evaluation chart is equivariant for the
original section conjugation. Its two marked lines and all `Fin n` regular
copies give the native free representation without changing the presentation,
coefficient depth, selected chart, or inverse cyclotomic character. -/
theorem exists_integral_modelMarkedH1Representation (hp : 2 < p) [Finite Δ]
    {M : ℕ} (hM : 0 < M) (m : ℕ)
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
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hu : u.val = sectionT
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul (x 0)),
      fun i δ => c (Additive.ofMul
        (MulAut.conjNormal (sectionT (reps δ)) (x i.succ))))) :
    let ρ : Representation R Δ H := sectionConjugationH1 (p ^ depth) π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup
    ∀ τ : Representation R Δ R,
      (∀ γ z, τ γ z = (↑((χ γ)⁻¹) : R) * z) →
      ∃ e : (((Representation.trivial R Δ R).prod τ).prod
        (Representation.free R Δ (Fin n))).Equiv ρ,
        ∀ z, e z = E.symm (z.1.1, z.1.2, fun i δ => (z.2 i).coeff δ) := by
  classical
  intro ρ τ hτ
  let : Fintype Δ := Fintype.ofFinite Δ
  let ν := E.symm (1, 0, 0)
  let t₀ := TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m
  have hν (γ : Δ) : ρ γ ν = ν := by
    obtain ⟨t, rfl⟩ := quotientProj_surjective J γ
    apply ContinuousAddMonoidHom.ext
    intro z
    have hAct := sectionConjugationH1_apply (p ^ depth) π sectionT
      (tameProjection_comp_tameSection p f n depth g β a b hf) J.toSubgroup t ν z.toMul
    exact hAct.trans (integral_markedUnramifiedCharacter_tame_conj
      p f n depth hf g β a b J hM m hJ reps u x E hu hx hEval t⁻¹ z.toMul)
  have hSlice (γ : Δ) (c₀ : R) (v : Fin n → Δ → R) :
      ρ γ (E.symm (0, c₀, v)) =
        E.symm (0, (↑((χ γ)⁻¹) : R) * c₀, fun i δ => v i (γ⁻¹ * δ)) :=
    integral_modelCharacter_sectionConjugation p f n depth hf g β a b J hp
      reps hReps χ hχσ hχτ hβ u x t₀ hu hx E hEval c₀ v γ
  have hDecomp (c₁ c₂ : R) (v : Fin n → Δ → R) :
      E.symm (c₁, c₂, v) = c₁ • ν + E.symm (0, c₂, v) := by
    apply E.injective
    rw [E.apply_symm_apply, map_add, map_smul]
    change (c₁, c₂, v) = c₁ • E (E.symm (1, 0, 0)) + E (E.symm (0, c₂, v))
    rw [E.apply_symm_apply, E.apply_symm_apply]
    ext i δ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  let c₀ : R[Δ] ≃ₗ[R] (Δ → R) := (MonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R Δ)
  let c : (Fin n →₀ R[Δ]) ≃ₗ[R] (Fin n → Δ → R) :=
    (Finsupp.linearEquivFunOnFinite R R[Δ] (Fin n)).trans
      (LinearEquiv.piCongrRight fun _ : Fin n => c₀)
  let d : ((R × R) × (Fin n →₀ R[Δ])) ≃ₗ[R] (R × R × (Fin n → Δ → R)) :=
    ((LinearEquiv.refl R (R × R)).prodCongr c).trans
      (LinearEquiv.prodAssoc R R R (Fin n → Δ → R))
  let e₀ := d.trans E.symm
  have he₀ (z : (R × R) × (Fin n →₀ R[Δ])) :
      e₀ z = E.symm (z.1.1, z.1.2, fun i δ => (z.2 i).coeff δ) := rfl
  have hPoint (γ : Δ) (A : Fin n →₀ R[Δ]) (i : Fin n) :
      (Representation.free R Δ (Fin n) γ A) i =
        Representation.leftRegular R Δ γ (A i) := by
    have h : (FunLike.evalLinearMap R (Fin n →₀ R[Δ]) i).comp (Representation.free R Δ (Fin n) γ) =
        (Representation.leftRegular R Δ γ).comp (FunLike.evalLinearMap R (Fin n →₀ R[Δ]) i) := by
      apply Finsupp.lhom_ext
      intro j y
      change (Representation.free R Δ (Fin n) γ (Finsupp.single j y)) i =
        Representation.leftRegular R Δ γ (Finsupp.single j y i)
      rw [Representation.finsupp_single]
      by_cases hij : j = i
      · subst i
        rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne' hij, Finsupp.single_eq_of_ne' hij, map_zero]
    exact DFunLike.congr_fun h A
  let e : (((Representation.trivial R Δ R).prod τ).prod
      (Representation.free R Δ (Fin n))).Equiv ρ :=
    Representation.Equiv.mk e₀ fun γ => LinearMap.ext fun z => by
      change E.symm (z.1.1, τ γ z.1.2,
        fun i δ => ((Representation.free R Δ (Fin n) γ z.2) i).coeff δ) = ρ γ (e₀ z)
      rw [he₀, hτ]
      simp only [hPoint, Representation.coeff_ofMulAction, smul_eq_mul]
      rw [hDecomp z.1.1 ((↑((χ γ)⁻¹) : R) * z.1.2)
          (fun i δ => (z.2 i).coeff (γ⁻¹ * δ)),
        hDecomp z.1.1 z.1.2 (fun i δ => (z.2 i).coeff δ), map_add, map_smul, hν, hSlice]
  exact ⟨e, he₀⟩

end JannsenWingberg.FiniteExtensionModel
