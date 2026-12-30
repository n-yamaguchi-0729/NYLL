/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.DirectScalarTargetLift

/-! # The marked arithmetic scalar lift from the first-layer comparison -/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open ClassFieldTower.ProP ClassFormation CyclotomicMarking Model ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

variable (p : ℕ) [Fact p.Prime]

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/ℚ_[p])
local notation "T" => TamePresentation.Carrier p
local notation "R₂" => ZMod (p ^ 2)
local notation "Γ[" π "," J "]" => (markedPreimage π J : Subgroup Gp)

variable {S : Type*} [Group S] [TopologicalSpace S] [DiscreteTopology S]

/-- After the marked first-layer comparison is supplied, the actual arithmetic
section and Kummer evaluation determine a continuous epimorphism onto the
concrete scalar target with exactly that first-layer reduction. -/
theorem exists_padic_directScalarTargetLift
    (π : Gp →ₜ* T) (s : T →ₜ* Gp) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (f : ℕ) (d : J.toSubgroup →ₜ* ZHatMul)
    (hd : ∀ t : J.toSubgroup, zHatMulNat f (d t).toAdd = (TamePresentation.degree p t.val).toAdd)
    (a : J.toSubgroup) (ha : d a = Multiplicative.ofAdd (1 : ZHat))
    (η : T →ₜ* S) (q : S →* T ⧸ J.toSubgroup)
    (hη : ∀ t, q (η t) = quotientProj J t) (β : (T ⧸ J.toSubgroup) →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker)
    (heC : (eC (Multiplicative.ofAdd 1)).val = η a.val)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (hFixed : ∀ x : Γ[π,J], (x : Gp) (ζ ^ p) = ζ ^ p)
    (hβ : ∀ t : T, padicPrimeSquareCyclotomicCharacter hζ (s t) = β (quotientProj J t))
    (hLayer : ∀ (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ[π,J])),
      IsMarkedPrimeSquareEvaluationCharacter p (markedPreimage π J).toOpenSubgroup
        (markedTameSectionRestriction p π s hs J a) ζ z →
      (∀ (t : T) (x : Γ[π,J]), z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (β (quotientProj J t) : R₂) * z (Additive.ofMul x)) →
      ∃ h : Γ[π,J] →ₜ* ScalarFirstCoordinates p (T ⧸ J.toSubgroup),
        ScalarFirstLayerMatches p π s hs J a z h) :
    let E := ScalarRegularTarget p q β
    letI : TopologicalSpace E := ⊥
    ∃ (z : ContinuousH1ZMod (p := p ^ 2) (G := Γ[π,J]))
      (h : Γ[π,J] →ₜ* ScalarFirstCoordinates p (T ⧸ J.toSubgroup))
      (Φ : Gp →ₜ* E)
      (hΦ : ∀ x, scalarRegularTargetProjection p q β (Φ x) = quotientProj J (π x)),
      IsMarkedPrimeSquareEvaluationCharacter p (markedPreimage π J).toOpenSubgroup
        (markedTameSectionRestriction p π s hs J a) ζ z ∧
      ScalarFirstLayerMatches p π s hs J a z h ∧
      Function.Surjective Φ ∧ (∀ t, Φ (s t) = SemidirectProduct.inr (η t)) ∧
      ∀ x : Γ[π,J], scalarTargetReduction p q β eC
        ⟨Φ x.val, (hΦ x.val).trans (quotientProj_eq_one_iff.mpr x.property)⟩ = h x := by
  let Γ := Γ[π,J]
  let πJ : Γ →ₜ* J.toSubgroup :=
    ⟨(π.toMonoidHom.comp Γ.subtype).codRestrict J.toSubgroup (fun x => x.property),
      (π.continuous_toFun.comp continuous_subtypeVal).subtype_mk _⟩
  let sJ := markedTameSectionRestriction p π s hs J
  have hp : p.Prime := Fact.out
  let red : ZHatMul →ₜ* Multiplicative (ZMod p) :=
    ⟨(zHatReduction p hp.pos).toAddMonoidHom.toMultiplicative,
      (zHatReduction p hp.pos).continuous_toFun⟩
  let ν := h1OfCharacter ((red.comp d).comp πJ)
  have hπa : πJ (sJ a) = a := Subtype.ext (DFunLike.congr_fun hs a.val)
  have hν : ν (Additive.ofMul (sJ a)) = 1 := by
    change (red (d (πJ (sJ a)))).toAdd = 1
    rw [hπa, ha]
    exact zHatReduction_one p hp.pos
  have hS (t : J.toSubgroup) : padicPrimeSquareCyclotomicCharacter hζ (s t.val) = 1 := by
    rw [hβ, quotientProj_eq_one_iff.mpr t.property, map_one]
  obtain ⟨z, hzNorm, hzAct⟩ :=
    exists_padic_markedPrimeSquareEvaluationCharacter p π s hs J hζ hFixed hS a ν hν
  have hz (t : T) (x : Γ) : z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
      (β (quotientProj J t) : R₂) * z (Additive.ofMul x) := by
    simpa only [hβ t] using hzAct t x
  obtain ⟨h, hh⟩ := hLayer z hzNorm hz
  obtain ⟨Φ, hΦ, hSurj, hSec, hRed⟩ :=
    exists_padic_directScalarTargetLift_of_character p π s hs J f d hd a ha
      η q hη β eC heC z hz h hh
  exact ⟨z, h, Φ, hΦ, hzNorm, hh, hSurj, hSec, hRed⟩

end JannsenWingberg.Arithmetic
