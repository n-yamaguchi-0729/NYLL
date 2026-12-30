/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Cohomology.ModPBocksteinNaturality

/-! # The scalarized Bockstein under the actual section action -/

public section

namespace JannsenWingberg

open ClassFieldTower.Cohomology ClassFieldTower.ProP

attribute [local instance] continuousH1ZModModule

universe u v

/-- The Bockstein transforms by the same scalar as the cup form, for the
same trace, quotient, section, and normalized marked pair. -/
theorem sectionH1_scalarizedBockstein_covariant
    {E : Type u} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {T : Type v} [Group T] [TopologicalSpace T]
    (p : ℕ) [Fact p.Prime]
    (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : Subgroup T) [J.Normal] [LocallyCompactSpace (J.comap π.toMonoidHom)]
    (η : T ⧸ J → ZMod p)
    (tr : continuousCohomologyZModPLifted p (J.comap π.toMonoidHom) 2 ≃+ ZMod p)
    (b : ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom) →ₗ[ZMod p]
      ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom) →ₗ[ZMod p] ZMod p)
    (hb : ∀ x y, b x y = tr (continuousH1CupProductLifted
      (p := p) (G := J.comap π.toMonoidHom) x y))
    (ν w : ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom))
    (hOne : b w ν = 1)
    (hCov : ∀ δ x y, b (sectionConjugationH1 p π s hs J δ x)
      (sectionConjugationH1 p π s hs J δ y) = η δ * b x y) :
    ∀ δ x, tr (modPBockstein p (sectionConjugationH1 p π s hs J δ x)) =
      η δ * tr (modPBockstein p x) := by
  let Γ := J.comap π.toMonoidHom
  let H := ContinuousH1ZMod (p := p) (G := Γ)
  let ρ := sectionConjugationH1 p π s hs J
  intro δ x
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J δ
  let f : Γ →ₜ* Γ :=
    { toMonoidHom := (MulAut.conjNormal (s t⁻¹)).toMonoidHom
      continuous_toFun :=
        ((continuous_const.mul continuous_subtypeVal).mul continuous_const).subtype_mk _ }
  have hf (c : H) : continuousH1ZModRestriction (p := p) f c = ρ (QuotientGroup.mk' J t) c := by
    apply ContinuousAddMonoidHom.ext
    intro g
    exact (continuousH1ZModRestriction_apply (p := p) f c g).trans
      (sectionConjugationH1_apply p π s hs J t c g.toMul).symm
  have hCup : tr (continuousH1CupProductLifted (p := p) (G := Γ)
      (continuousH1ZModRestriction (p := p) f w) (continuousH1ZModRestriction (p := p) f ν)) =
      η (QuotientGroup.mk' J t) := by
    rw [hf, hf, ← hb, hCov, hOne, mul_one]
  have h := scalarizedModPBockstein_restriction_of_cup p f tr w ν _
    ((hb w ν).symm.trans hOne) hCup x
  rw [hf] at h
  exact h

end JannsenWingberg
