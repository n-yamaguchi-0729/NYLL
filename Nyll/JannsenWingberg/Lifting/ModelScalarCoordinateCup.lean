/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelMarkedScalarCup
public import Nyll.JannsenWingberg.Lifting.ModelMarkedScalarRestriction
public import Nyll.JannsenWingberg.Lifting.ModelSecondLayerPresentation

/-! # The scalar wedge coefficient from the model's first coordinate chart -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)
open scoped commutatorElement

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The two scalar entries of the first quotient have nonzero cup. The calculation uses
their evaluations on the model marking and permits a unit cyclotomic normalization. -/
theorem scalarFirstCoordinateCup_ne_zero
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (e : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (he : ∀ c, e c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (F : X → ScalarFirstCoordinates p Δ) (c : R) (hc : c ≠ 0)
    (hU : F u = (Multiplicative.ofAdd 1, 1))
    (hX₀ : F x₀ = (1, Multiplicative.ofAdd (c, 0)))
    (hX₁ : ∀ δ, let z := F (MulAut.conjNormal (tameSection p h (s δ)) x₁)
      z.1 = 1 ∧ z.2.toAdd.1 = 0)
    {d : ℕ} (ν : Fin d ≃ Option (Option Δ)) (i₀ i₁ : Fin d)
    (hν₀ : ν i₀ = none) (hν₁ : ν i₁ = some none)
    (r : X →ₜ* Multiplicative (Fin d → R))
    (hr : ∀ x, r x = scalarFirstCoordinatesPi p ν (F x)) :
    let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
    continuousH1CupClassLifted (a i₀) (a i₁) ≠ 0 := by
  intro a
  have hCup := markedScalarCup_ne_zero_on_factorialPreimage p h J hp hM m hJ s χ hχσ hχτ hh
    u x₀ x₁ e hu hx₀ hx₁ he
  have hChar (i : Fin d) (x : X) : a i (Additive.ofMul x) = (r x).toAdd i := by
    change (continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i))
      (Additive.ofMul x) = _
    rw [continuousH1ZModRestriction_apply, toMul_ofMul]
    exact (finiteCoordinateCharacter_apply i _).trans rfl
  have hA (x : X) : a i₀ (Additive.ofMul x) = (F x).1.toAdd := by
    rw [hChar, hr, scalarFirstCoordinatesPi_apply, hν₀, Option.elim_none]
  have hB (x : X) : a i₁ (Additive.ofMul x) = (F x).2.toAdd.1 := by
    rw [hChar, hr, scalarFirstCoordinatesPi_apply, hν₁, Option.elim_some, Option.elim_none]
  have hE₀ : e (a i₀) = (1, 0, 0) := by
    rw [he]
    apply Prod.ext
    · exact (hA u).trans
        (congrArg (fun z : ScalarFirstCoordinates p Δ => z.1.toAdd) hU)
    · apply Prod.ext
      · exact (hA x₀).trans
          (congrArg (fun z : ScalarFirstCoordinates p Δ => z.1.toAdd) hX₀)
      · funext δ
        exact (hA (MulAut.conjNormal (tameSection p h (s δ)) x₁)).trans
          (congrArg Multiplicative.toAdd (hX₁ δ).1)
  have hE₁ : e (a i₁) = (0, c, 0) := by
    rw [he]
    apply Prod.ext
    · exact (hB u).trans
        (congrArg (fun z : ScalarFirstCoordinates p Δ => z.2.toAdd.1) hU)
    · apply Prod.ext
      · exact (hB x₀).trans
          (congrArg (fun z : ScalarFirstCoordinates p Δ => z.2.toAdd.1) hX₀)
      · funext δ
        exact (hB (MulAut.conjNormal (tameSection p h (s δ)) x₁)).trans (hX₁ δ).2
  have e₀ : a i₀ = e.symm (1, 0, 0) := (e.symm_apply_eq.mpr hE₀.symm).symm
  have e₁ : a i₁ = c • e.symm (0, 1, 0) := by
    apply e.injective
    rw [hE₁, map_smul, e.apply_symm_apply]
    apply Prod.ext
    · exact (smul_zero c).symm
    · apply Prod.ext
      · exact (mul_one c).symm
      · exact (smul_zero c).symm
  rw [e₀, e₁, continuousH1CupClassLifted_smul_right]
  intro hz
  rcases smul_eq_zero.mp hz with h | h
  · exact hc h
  · exact hCup h

/-- The relation of the actual second model quotient has nonzero scalar exterior
coefficient. Both its trace and its coordinate presentation are constructed from the
model; the scalar marking is read in the original finite scalar quotient. -/
theorem exists_modelSecondLayerPresentation_with_scalarCoefficient
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J)) (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (eH : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (heH : ∀ a, eH a = (a (Additive.ofMul u), a (Additive.ofMul x₀),
      fun δ => a (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    {d : ℕ} (ν : Fin d ≃ Option (Option Δ)) (i₀ i₁ : Fin d) (hi : i₀ < i₁)
    (hν₀ : ν i₀ = none) (hν₁ : ν i₁ = some none)
    {S : Type} [Group S] (q : S →* Δ) (β : Δ →* (ZMod (p ^ 2))ˣ)
    (eC : Multiplicative (ZMod (p ^ 2)) ≃* q.ker)
    [TopologicalSpace (ScalarRegularTarget p q β)] [DiscreteTopology (ScalarRegularTarget p q β)]
    (Φ : Carrier p h →ₜ* ScalarRegularTarget p q β) (hΦ : Function.Surjective Φ)
    (hMark : ∀ x, scalarRegularTargetProjection p q β (Φ x) =
      quotientProj J (tameProjection p h x))
    (c : R) (hc : c ≠ 0)
    (hU : markedScalarFirstMap p h J q β eC Φ hMark u = (Multiplicative.ofAdd 1, 1))
    (hX₀ : markedScalarFirstMap p h J q β eC Φ hMark x₀ =
      (1, Multiplicative.ofAdd (c, 0)))
    (hX₁ : ∀ δ,
      let z := markedScalarFirstMap p h J q β eC Φ hMark
        (MulAut.conjNormal (tameSection p h (s δ)) x₁)
      z.1 = 1 ∧ z.2.toAdd.1 = 0) :
    let N := (LowerQCentral.term (G := X) p 2).topologicalClosure
    let : N.Normal := Subgroup.is_normal_topologicalClosure _
    let j := ProCGroups.ContinuousMonoidHom.quotientMk N
    let P := Subtype (fun t : Fin d × Fin d => Prod.fst t < Prod.snd t)
    let W := (Fin d ⊕ P) → R
    ∃ (r : X →ₜ* Multiplicative (Fin d → R))
      (tr : continuousCohomologyZModPLifted p X 2 →ₗ[R] R),
      Function.Surjective r ∧ r.toMonoidHom.ker = closedPowerCommutator p X ∧
      Function.Injective tr ∧
      (∀ x : X, r x = scalarFirstCoordinatesPi p ν
        (markedScalarFirstMap p h J q β eC Φ hMark x)) ∧
      let a (i : Fin d) := continuousH1ZModRestriction (p := p) r (finiteCoordinateCharacter i)
      let ρ : W := Sum.elim (fun i => tr (modPBockstein p (a i)))
        (fun t => tr (continuousH1CupClassLifted (a t.val.1) (a t.val.2)))
      ρ (Sum.inr ⟨(i₀, i₁), hi⟩) ≠ 0 ∧
      ∃ (q₂ : X ⧸ N →ₜ* Multiplicative (Fin d → R)) (y : Fin d → X ⧸ N)
        (e : (W ⧸ Submodule.span R {ρ}) ≃+ Additive q₂.toMonoidHom.ker),
        q₂.comp j = r ∧ (∀ i, q₂ (y i) = finiteClassTwoBasis i) ∧
        (∀ i : Fin d, ((e (Submodule.Quotient.mk (Pi.single (Sum.inl i) 1))).toMul).val =
          y i ^ p) ∧
        ∀ t : P, ((e (Submodule.Quotient.mk (Pi.single (Sum.inr t) 1))).toMul).val =
          ⁅y t.val.1, y t.val.2⁆ := by
  intro N inst j P W
  let : Fintype Δ := Fintype.ofFinite Δ
  obtain ⟨r, tr, hr, hKer, htr, hCoord, _, hSecond⟩ :=
    exists_modelSecondLayerPresentation p hp h J s hs χ hχσ hχτ hh ν q β eC Φ hΦ hMark
  have hChart (x : X) : r x = scalarFirstCoordinatesPi p ν
      (markedScalarFirstMap p h J q β eC Φ hMark x) := by
    have hMap := markedScalarFirstMap_apply p h J q β eC Φ hMark x
    exact (hCoord x).trans (congrArg (scalarFirstCoordinatesPi p ν) hMap).symm
  refine ⟨r, tr, hr, hKer, htr, hChart, ?_, hSecond⟩
  have hCup := scalarFirstCoordinateCup_ne_zero p h J hp hM m hJ s χ hχσ hχτ hh
    u x₀ x₁ eH hu hx₀ hx₁ heH (markedScalarFirstMap p h J q β eC Φ hMark)
    c hc hU hX₀ hX₁ ν i₀ i₁ hν₀ hν₁ r hChart
  intro hZero
  exact hCup (htr (hZero.trans (map_zero tr).symm))

end JannsenWingberg.Model
