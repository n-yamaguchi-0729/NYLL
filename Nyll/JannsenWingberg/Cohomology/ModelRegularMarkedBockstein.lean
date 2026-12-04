/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularBockstein
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein
public import Nyll.JannsenWingberg.Cohomology.ModelRelatorKernelEvaluation
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionRelativeFree
public import Nyll.JannsenWingberg.Presentation.FiniteExtensionModelTame
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein
public import Mathlib.LinearAlgebra.Prod

/-! # The marked regular Bockstein functional with a specified trace -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.Presentations ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "π" => tameProjection p h
local notation "X" => markedPreimage π J
local notation "H" => ContinuousH1ZMod (p := p) (G := X)

local instance instMarkedRegularBocksteinTopologicalGroup
    {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (v : A →ₜ* B) (K : OpenNormalSubgroup B) :
    IsTopologicalGroup (markedPreimage v K) :=
  inferInstanceAs (IsTopologicalGroup (↥(markedPreimage v K : Subgroup A)))

/-- The ordinary Bockstein on the actual marked regular slice gives a nonzero
functional for the specified injective trace. Its left-translation character is
the inverse cyclotomic character. -/
theorem exists_modelRegularBocksteinFunctional (hp : 2 < p) [Finite Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.1 = tameSection p h t₀)
    (hx₀ : x₀.1 = generator p h .wildZero) (hx₁ : x₁.1 = generator p h .wildOne)
    (E : H ≃ₗ[ZMod p] (ZMod p × ZMod p × (Δ → ZMod p)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (tr : continuousCohomologyZModPLifted p X 2 →ₗ[ZMod p] ZMod p)
    (htr : Function.Injective tr) :
    let χR := (Units.map PadicInt.toZMod.toMonoidHom).comp χ
    let r (a : Δ → ZMod p) := E.symm (0, 0, a)
    ∃ β : Module.Dual (ZMod p) (Δ → ZMod p),
      (∀ x, β x = tr (modPBockstein p (r x))) ∧ β ≠ 0 ∧
      ∀ (g : Δ) (x : Δ → ZMod p),
        β (fun z => x (g⁻¹ * z)) = (↑((χR g)⁻¹) : ZMod p) * β x := by
  classical
  intro χR r
  let : Fintype Δ := Fintype.ofFinite Δ
  let : CompactSpace X := isCompact_iff_compactSpace.mp (X).toOpenSubgroup.isClosed.isCompact
  let R := ZMod p
  let V := Δ → R
  let i : V →ₗ[R] H := E.symm.toLinearMap.comp
    ((0 : V →ₗ[R] R).prod ((0 : V →ₗ[R] R).prod (LinearMap.id : V →ₗ[R] V)))
  let B : H →ₗ[R] continuousCohomologyZModPLifted p X 2 :=
    { toFun := modPBockstein p
      map_add' := modPBockstein_add p
      map_smul' := modPBockstein_smul p }
  obtain ⟨tr₀, htr₀, _, hReg⟩ := exists_modelH2Trace_bockstein_on_tamePreimage p h J hp
    s hs χ hχσ hχτ hh
  have hTrace (x : V) : tr₀ (B (i x)) = modelCharacterTrace χR x := by
    obtain ⟨a, hTame, hZero, hOne, hB⟩ := hReg x
    have hX₀ : x₀.1 = tameSection p h 1 * generator p h .wildZero *
        (tameSection p h 1)⁻¹ := by
      simpa only [map_one, one_mul, inv_one, mul_one] using hx₀
    have hValues (δ : Δ) :
        a (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = x δ := by
      have hv : (MulAut.conjNormal (tameSection p h (s δ)) x₁).val =
          tameSection p h (s δ) * generator p h .wildOne *
            (tameSection p h (s δ))⁻¹ := by
        rw [MulAut.conjNormal_apply, hx₁]
      exact (hOne (s δ) _ hv).trans (congrArg x (hs δ))
    have hA : E a = (0, 0, x) := by
      rw [hEval]
      exact Prod.ext (hTame t₀ u hu) (Prod.ext (hZero 1 x₀ hX₀) (funext hValues))
    have hIdent : a = i x := by
      apply E.injective
      exact hA.trans (E.apply_symm_apply (0, 0, x)).symm
    change tr₀ (modPBockstein p (i x)) = _
    rw [← hIdent]
    exact hB
  let β : Module.Dual R V := tr.comp (B.comp i)
  have hNonzero : β ≠ 0 := by
    intro hZero
    obtain ⟨x, hx⟩ := modelCharacterTrace_surj χR (1 : R)
    have hClass : B (i x) = 0 := by
      apply htr
      rw [map_zero]
      exact DFunLike.congr_fun hZero x
    have hOne : tr₀ (B (i x)) = 1 := (hTrace x).trans hx
    rw [hClass, map_zero] at hOne
    exact zero_ne_one hOne
  refine ⟨β, fun _ => rfl, hNonzero, ?_⟩
  intro g x
  have hClass : B (i (fun z => x (g⁻¹ * z))) =
      (↑((χR g)⁻¹) : R) • B (i x) := by
    apply htr₀
    rw [map_smul, hTrace, hTrace, smul_eq_mul]
    exact modelCharacterTrace_leftTranslation χR g x
  change tr (B (i (fun z => x (g⁻¹ * z)))) = (↑((χR g)⁻¹) : R) * tr (B (i x))
  rw [hClass, map_smul, smul_eq_mul]

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTower.ProP.FreeProPH2Cocycle
open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "φ" => fromRelativeFree p f n depth g β a b
local notation "πF" => ContinuousMonoidHom.comp
  (tameProjection p f n depth g β a b hf) (fromRelativeFree p f n depth g β a b)
local notation "U" => (markedPreimage (ContinuousMonoidHom.comp
  (tameProjection p f n depth g β a b hf) (fromRelativeFree p f n depth g β a b)) J :
    Subgroup (RelativeFree p f n))
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "j" => markedRestriction (πE := πF) (πG := π) φ rfl J
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The actual integral Bockstein on every marked regular profile has the
first regular weighted trace as its value. The stated trace is retained,
including its given unit normalization, and the resulting functional is
surjective and transforms by the original inverse cyclotomic character. -/
theorem exists_integral_modelRegularBocksteinFunctional
    (hp : 2 < p) (hn : 0 < n) [Fintype Δ]
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (u : X) (x : Fin (n + 1) → X) (t₀ : T)
    (hu : u.val = tameSection p f n depth g β a b t₀)
    (hx : ∀ i, (x i).val = generator p f n depth g β a b (.inr i))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (tr : continuousCohomologyZModPLifted (p ^ depth) X 2 →ₗ[R] R) (c : Rˣ) :
    let Q : ℕ+ := ⟨p ^ depth, pow_pos (Fact.out : p.Prime).pos depth⟩
    let : CompactSpace X :=
      isCompact_iff_compactSpace.mp (markedPreimage π J).toOpenSubgroup.isClosed.isCompact
    (∀ (z : trivialZModPCocyclesLifted (p ^ depth) X 2)
      (l : U →ₜ* H2CocycleExtension z)
      (hl : (H2CocycleExtension.projection z).comp l = j),
      tr (ContinuousCohomology.π (trivialZModPLifted (p ^ depth) X) 2 z) =
        (c : R) * modelCharacterTrace χ
          (relatorKernelEvaluation p f n depth hf g β a b J (p ^ depth) reps
            (invariantKernelCharacterOfLift (p := p ^ depth) («U» := U) (Z := X)
              j z l hl))) →
    let r (A : Fin n → Δ → R) : H := E.symm (0, 0, A)
    ∃ B : Module.Dual R (Fin n → Δ → R),
      (∀ A, B A = tr (integralBockstein (G := X) Q (r A))) ∧
      (∀ A, B A = (c : R) * modelCharacterTrace χ (A ⟨0, hn⟩)) ∧
      Function.Surjective B ∧
      ∀ (δ : Δ) (A : Fin n → Δ → R),
        B (fun i z => A i (δ⁻¹ * z)) = (↑((χ δ)⁻¹) : R) * B A := by
  intro Q instCompact hFormula r
  let V := Fin n → Δ → R
  let i : V →ₗ[R] H := E.symm.toLinearMap.comp
    ((0 : V →ₗ[R] R).prod ((0 : V →ₗ[R] R).prod (LinearMap.id : V →ₗ[R] V)))
  let bock : H →ₗ[R] continuousCohomologyZModPLifted (p ^ depth) X 2 :=
    { toFun := integralBockstein (G := X) Q
      map_add' := integralBockstein_add Q
      map_smul' := integralBockstein_smul Q }
  have hValue (A : V) :
      tr (bock (i A)) = (c : R) * modelCharacterTrace χ (A ⟨0, hn⟩) := by
    have supplied := exists_cofinal_integral_regular_cocycleLift
      p f n depth hf g β a b J hp hn reps hReps
    obtain ⟨α, hTame, hZero, hRegular, l, hl, hRel⟩ := supplied A
    change H at α
    have hX₀ : (x 0).val = tameSection p f n depth g β a b (1 : T) *
        generator p f n depth g β a b (.inr 0) *
          (tameSection p f n depth g β a b (1 : T))⁻¹ := by
      rw [map_one, one_mul, inv_one, mul_one]
      exact hx 0
    have hValues (k : Fin n) (δ : Δ) :
        α (Additive.ofMul
          (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x k.succ))) =
            A k δ := by
      have hw : (MulAut.conjNormal
          (tameSection p f n depth g β a b (reps δ)) (x k.succ)).val =
          tameSection p f n depth g β a b (reps δ) *
            generator p f n depth g β a b (.inr k.succ) *
              (tameSection p f n depth g β a b (reps δ))⁻¹ := by
        change tameSection p f n depth g β a b (reps δ) * (x k.succ).val *
          (tameSection p f n depth g β a b (reps δ))⁻¹ = _
        rw [hx]
      exact (hRegular k (reps δ) _ hw).trans (congrArg (A k) (hReps δ))
    have hα : α = i A := by
      apply E.injective
      change E α = E (E.symm (0, 0, A))
      rw [E.apply_symm_apply, hEval]
      exact Prod.ext (hTame t₀ u hu)
        (Prod.ext (hZero 1 (x 0) hX₀) (funext fun k => funext fun δ => hValues k δ))
    have hTrace := hFormula (integralBocksteinCocycle (G := X) Q α) l hl
    change tr (integralBockstein (G := X) Q α) = _ at hTrace
    have hValueα : tr (bock α) = (c : R) * modelCharacterTrace χ (A ⟨0, hn⟩) :=
      hTrace.trans (congrArg (fun v : Δ → R => (c : R) * modelCharacterTrace χ v) hRel)
    exact (congrArg (fun z : H => tr (bock z)) hα).symm.trans hValueα
  let B : Module.Dual R V := tr.comp (bock.comp i)
  have hB (A : V) : B A = (c : R) * modelCharacterTrace χ (A ⟨0, hn⟩) := hValue A
  refine ⟨B, fun _ => rfl, hB, ?_, ?_⟩
  · intro z
    obtain ⟨v, hv⟩ := modelCharacterTrace_surj χ ((↑(c⁻¹) : R) * z)
    refine ⟨fun _ => v, ?_⟩
    rw [hB]
    rw [hv, ← mul_assoc, Units.mul_inv, one_mul]
  · intro δ A
    rw [hB, hB, modelCharacterTrace_leftTranslation]
    exact mul_left_comm (c : R) (↑((χ δ)⁻¹) : R) _

end JannsenWingberg.FiniteExtensionModel
