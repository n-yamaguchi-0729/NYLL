/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.InitialQuotients
public import Nyll.JannsenWingberg.Lifting.SecondLayerFiniteness
public import Nyll.JannsenWingberg.Lifting.FirstLayerFiniteness
public import Nyll.JannsenWingberg.Lifting.ModelScalarFirstLayer

/-! # The finite model quotient through the first two wild layers -/

public section

namespace JannsenWingberg.Model

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientFinite quotientProj_eq_one_iff quotientProj)

variable (p : ℕ) [Fact p.Prime]

local notation "T" => TamePresentation.Carrier p

/-- Above a compatible tame level the closed second power–central subgroup
of the model preimage gives an open normal kernel of the original model. -/
theorem exists_openNormal_secondModelLayer (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup T) (χ : T ⧸ (J : Subgroup T) →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1) :
    let D := markedPreimage (tameProjection p h) J
    ∃ E : OpenNormalSubgroup (Carrier p h), (E : Subgroup (Carrier p h)) =
      (LowerQCentral.term (G := D.toSubgroup) p 2).topologicalClosure.map D.toSubgroup.subtype := by
  intro D
  obtain ⟨F, hF⟩ := exists_openNormal_firstModelLayer p hp h J χ hχσ hχτ hh
  let A := closedPowerCommutator p D.toSubgroup
  let q := (quotientProj F).toMonoidHom.comp D.toSubgroup.subtype
  have hker : A = q.ker := by
    ext x
    change x ∈ A ↔ quotientProj F x.val = 1
    rw [quotientProj_eq_one_iff, hF]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      exact (Subtype.ext hxy : y = x) ▸ hy
  let : A.Normal := closedPowerCommutator_normal p D.toSubgroup
  let : Finite (Carrier p h ⧸ (F : Subgroup (Carrier p h))) := quotientFinite F
  have hq : Function.Injective (QuotientGroup.lift A q hker.le) :=
    (QuotientGroup.injective_lift_iff A q hker.le).mpr hker
  let : Finite (powerCommutatorQuotient p D.toSubgroup) := Finite.of_injective _ hq
  exact exists_openNormal_lowerQCentral_second p (Fact.out : p.Prime).pos D

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.ProP ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_surjective)

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "X" => Carrier p f n depth g β a b
local notation "π" => tameProjection p f n depth g β a b hf

/-- The same integral character coordinates make both original initial global
model quotients finite for every multiplicity and wild depth. Their kernels
are exactly the first and second closed lower-Q terms of the original tame
preimage, with all presentation parameters unchanged. -/
theorem exists_openNormal_initialModelLayers
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M k)
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) : R) ^ j) :
    let D := markedPreimage π J
    ∃ E₁ E₂ : OpenNormalSubgroup X,
      E₁.toSubgroup = (closedPowerCommutator (p ^ depth) D.toSubgroup).map
        D.toSubgroup.subtype ∧
      E₂.toSubgroup = (LowerQCentral.term (G := D.toSubgroup) (p ^ depth) 2).topologicalClosure.map
        D.toSubgroup.subtype := by
  classical
  intro D
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let : Fintype Δ := Fintype.ofFinite Δ
  let I := Option (Option (Fin n × Δ))
  let d := Fintype.card I
  let κ : Fin d ≃ I := (Fintype.equivFin I).symm
  obtain ⟨reps, hReps⟩ := (quotientProj_surjective J).hasRightInverse
  obtain ⟨_, _, _, r, _, _, _, _, hKer, _, _, _⟩ :=
    exists_integralFirstLayerPresentation p f n depth hf g β a b J
      hp hM k hJ reps hReps χ hχσ hχτ hβ κ
  let A := closedPowerCommutator (p ^ depth) D.toSubgroup
  let : A.Normal := closedPowerCommutator_normal (p ^ depth) D.toSubgroup
  have hA : A = r.toMonoidHom.ker := hKer.symm
  have hInjective : Function.Injective (QuotientGroup.lift A r.toMonoidHom hA.le) :=
    (QuotientGroup.injective_lift_iff A r.toMonoidHom hA.le).mpr hA
  let : Finite (powerCommutatorQuotient (p ^ depth) D.toSubgroup) :=
    Finite.of_injective _ hInjective
  obtain ⟨E₁, hE₁⟩ := exists_openNormal_closedPowerCommutator_of_finite_quotient (p ^ depth) D
  obtain ⟨E₂, hE₂⟩ := exists_openNormal_lowerQCentral_second
    (p ^ depth) (pow_pos (Fact.out : p.Prime).pos depth) D
  exact ⟨E₁, E₂, hE₁, hE₂⟩

end JannsenWingberg.FiniteExtensionModel
