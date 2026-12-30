/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularCupTrace
public import Nyll.JannsenWingberg.Cohomology.TameCupMarkedFaces

/-! # The actual cup on the marked regular coordinate slice -/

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

local instance instMarkedRegularSliceTopologicalGroup
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : A →ₜ* B) (K : OpenNormalSubgroup B) :
    IsTopologicalGroup (markedPreimage v K) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v K : Subgroup A)))

/-- The exact regular cup trace holds on the regular coordinate slice of any
marking using tame Frobenius and the two stated wild generators. -/
theorem exists_modelRegularCupTrace_on_markedCoordinateSlice (hp : 2 < p) [Fintype Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)))) :
    let q := quotientProj J
    let C := ZMod.ringEquivCongr (pow_one p)
    let e := Nat.card (Subgroup.zpowers (profinitePower (q (TamePresentation.tau p)) π₂) ⊔
      Subgroup.zpowers (profinitePower (q (TamePresentation.sigma p)) π₂) : Subgroup Δ)
    let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id Δ)
      (q (TamePresentation.sigma p)) (q (TamePresentation.tau p)) e
    let χ₀ := (Units.map (PadicInt.toZModPow (p := p) 1).toMonoidHom).comp χ
    let r (a : Δ → ZMod (p ^ 1)) := E.symm (0, 0, fun z => C (a z))
    ∃ tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p, Function.Injective tr ∧
      ∀ a b, tr (continuousH1CupClassLifted (r a) (r b)) =
        C (modelCharacterTrace χ₀ (fun z => a z * Y b z - b z * Y a z)) := by
  intro q C e Y χ₀ r
  let f := fromRelativeFree p h
  let U := markedPreimage ((π).comp f) J
  let j : U →ₜ* X := markedRestriction (πE := (π).comp f) (πG := π) f rfl J
  have hf (i : Generator) : f (relativeGenerator p i) = generator p h i :=
    fromRelativeFree_mk p h _
  let u₀ : U := ⟨relativeTameSection p t₀, by
    change π (f (relativeTameSection p t₀)) ∈ (J : Subgroup T)
    rw [fromRelativeFree_tameSection, ← hu]
    exact u.property⟩
  have hU : j u₀ = u := Subtype.ext ((fromRelativeFree_tameSection p h t₀).trans hu.symm)
  let v₀ : U := ⟨relativeGenerator p .wildZero, by
    change π (f (relativeGenerator p .wildZero)) ∈ (J : Subgroup T)
    rw [hf, tameProjection_wildZero]
    exact (J : Subgroup T).one_mem⟩
  have hV : j v₀ = x₀ := Subtype.ext ((hf .wildZero).trans hx₀.symm)
  have hv₀ : (v₀ : RelativeFree p) =
      relativeTameSection p 1 * relativeGenerator p .wildZero * (relativeTameSection p 1)⁻¹ := by
    simp only [v₀, map_one, one_mul, inv_one, mul_one]
  let w (z : Δ) := MulAut.conjNormal (tameSection p h (s z)) x₁
  let v (z : Δ) := relativeTameSection p (s z) * relativeGenerator p .wildOne *
    (relativeTameSection p (s z))⁻¹
  have hW (z : Δ) : f (v z) = (w z : X).val := by
    change f (relativeTameSection p (s z) * relativeGenerator p .wildOne *
      (relativeTameSection p (s z))⁻¹) =
      tameSection p h (s z) * x₁.val * (tameSection p h (s z))⁻¹
    rw [map_mul, map_mul, map_inv, fromRelativeFree_tameSection, hf, hx₁]
  let v₁ (z : Δ) : U := ⟨v z, by
    change π (f (v z)) ∈ (J : Subgroup T)
    rw [hW]
    exact (w z).property⟩
  have hV₁ (z : Δ) : j (v₁ z) = w z := Subtype.ext (hW z)
  obtain ⟨tr, hInj, hTrace⟩ :=
    exists_modelRegularCupTrace_on_tamePreimage p hp h J s hs χ hχσ hχτ hh
  refine ⟨tr, hInj, ?_⟩
  intro a b
  obtain ⟨α, β, hZero, hReg, hTr⟩ := hTrace a b
  have haU := hZero t₀ u₀ (Or.inl rfl)
  have haV := hZero 1 v₀ (Or.inr hv₀)
  rw [hU] at haU
  rw [hV] at haV
  have hVals (z : Δ) :
      α (Additive.ofMul (w z)) = C (a z) ∧ β (Additive.ofMul (w z)) = C (b z) := by
    have hh := hReg (s z) (v₁ z) rfl
    rwa [hV₁, hs] at hh
  have hα : α = r a := by
    apply E.injective
    change E α = E (E.symm (0, 0, fun z => C (a z)))
    rw [E.apply_symm_apply, hEval]
    exact Prod.ext haU.1 (Prod.ext haV.1 (funext fun z => (hVals z).1))
  have hβ : β = r b := by
    apply E.injective
    change E β = E (E.symm (0, 0, fun z => C (b z)))
    rw [E.apply_symm_apply, hEval]
    exact Prod.ext haU.2 (Prod.ext haV.2 (funext fun z => (hVals z).2))
  simpa only [hα, hβ] using hTr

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
local notation "π" => tameProjection p f n depth g β a b hf
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)
local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

/-- On the actual full model's marked coordinate slice, the integral cup is
exactly the ordered determinant formula of the original relator. The supplied
coordinate equivalence is the same one evaluated on the stated Frobenius and
all wild generators; the proof identifies the already constructed characters
in that equivalence and retains their actual faithful degree-two trace. -/
theorem exists_integral_modelRegularCupTrace_on_markedCoordinateSlice
    (hp : 2 < p) [Fintype Δ]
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
    let r (A : Fin n → Δ → R) : H := E.symm (0, 0, A)
    ∃ tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R,
      Function.Injective tr ∧ ∀ A B : Fin n → Δ → R,
      let A' (i : ℕ) : Δ → R := if hi : i < n + 1 then Fin.cases 0 A ⟨i, hi⟩ else 0
      let B' (i : ℕ) : Δ → R := if hi : i < n + 1 then Fin.cases 0 B ⟨i, hi⟩ else 0
      let det (i j : ℕ) (z : Δ) := A' i z * B' j z - B' i z * A' j z
      let C (z : Δ) :=
        if n % 2 = 0 then
          ((List.range (n / 2)).map (fun j => det (2 * j + 1) (2 * j + 2) z)).sum
        else
          A' 1 z * Y (B' 1) z - B' 1 z * Y (A' 1) z +
            ((List.range ((n - 1) / 2)).map (fun j => det (2 * j + 2) (2 * j + 3) z)).sum
      tr (continuousH1CupClassLifted (p := p ^ depth) (G := X) (r A) (r B)) =
        modelCharacterTrace χ C := by
  intro q σ₂ τ₂ U₁ V₁ W₁ Z₁ N ρ P Y r
  have suppliedTrace := exists_integral_modelRegularCupTrace_on_tamePreimage
    p f n depth hf g β a b J hp reps hReps χ hχσ hχτ hβ
  obtain ⟨tr, htr, hTrace⟩ := suppliedTrace
  refine ⟨tr, htr, ?_⟩
  intro A B A' B' det C
  obtain ⟨α, η, hTame, hScalar, hRegular, hCup⟩ := hTrace A B
  have hU := hTame t₀ u hu
  have hX₀ : (x 0).val = tameSection p f n depth g β a b (1 : T) *
      generator p f n depth g β a b (.inr 0) *
        (tameSection p f n depth g β a b (1 : T))⁻¹ := by
    rw [map_one, one_mul, inv_one, mul_one]
    exact hx 0
  have hZero := hScalar 1 (x 0) hX₀
  let w (i : Fin n) (δ : Δ) :=
    MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)
  have hValues (i : Fin n) (δ : Δ) :
      α (Additive.ofMul (w i δ)) = A i δ ∧ η (Additive.ofMul (w i δ)) = B i δ := by
    have hw : (w i δ).val = tameSection p f n depth g β a b (reps δ) *
        generator p f n depth g β a b (.inr i.succ) *
          (tameSection p f n depth g β a b (reps δ))⁻¹ := by
      change tameSection p f n depth g β a b (reps δ) * (x i.succ).val *
        (tameSection p f n depth g β a b (reps δ))⁻¹ = _
      rw [hx]
    have hValues := hRegular i (reps δ) (w i δ) hw
    exact ⟨hValues.1.trans (congrArg (A i) (hReps δ)),
      hValues.2.trans (congrArg (B i) (hReps δ))⟩
  have hα : α = r A := by
    apply E.injective
    change E α = E (E.symm (0, 0, A))
    rw [E.apply_symm_apply, hEval]
    exact Prod.ext hU.1 (Prod.ext hZero.1
      (funext fun i => funext fun δ => (hValues i δ).1))
  have hη : η = r B := by
    apply E.injective
    change E η = E (E.symm (0, 0, B))
    rw [E.apply_symm_apply, hEval]
    exact Prod.ext hU.2 (Prod.ext hZero.2
      (funext fun i => funext fun δ => (hValues i δ).2))
  simpa only [hα, hη] using hCup

end JannsenWingberg.FiniteExtensionModel
