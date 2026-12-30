/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluationReduction
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteIntegerCore
public import Mathlib.Data.ZMod.Units

/-! # Actions on the two specified arithmetic characters -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTower.ProP ClassFormation

attribute [local instance] continuousH1ZModModule

variable {E : Type*} {T : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group T] [TopologicalSpace T]
  (p : ℕ)
  (π : E →ₜ* T) (s : T →ₜ* E) (hs : π.comp s = ContinuousMonoidHom.id T)
  (J : Subgroup T) [J.Normal]

/-- The reduction of the caller's invariant integral degree is invariant
under the same section action. The degree character is not chosen again. -/
theorem sectionH1_zHatReduction_invariant_of_pos (hp : 0 < p)
    (d : J.comap π.toMonoidHom →ₜ* ZHatMul)
    (hInv : ∀ (t : T) (x : J.comap π.toMonoidHom),
      d (MulAut.conjNormal (s t) x) = d x) :
    let ν := (zHatReduction p hp).comp
      ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
    ∀ δ, sectionConjugationH1 p π s hs J δ ν = ν := by
  intro ν δ
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J δ
  apply ContinuousAddMonoidHom.ext
  intro x
  apply (sectionConjugationH1_apply p π s hs J t ν x.toMul).trans
  exact congrArg (fun z : ZHatMul =>
    zHatReduction p hp z.toAdd) (hInv t⁻¹ x.toMul)

/-- The prime-coefficient form of the same invariant integral degree. -/
theorem sectionH1_zHatReduction_invariant [Fact p.Prime]
    (d : J.comap π.toMonoidHom →ₜ* ZHatMul)
    (hInv : ∀ (t : T) (x : J.comap π.toMonoidHom),
      d (MulAut.conjNormal (s t) x) = d x) :
    let ν := (zHatReduction p (Fact.out : p.Prime).pos).comp
      ⟨d.toMonoidHom.toAdditive, d.continuous_toFun⟩
    ∀ δ, sectionConjugationH1 p π s hs J δ ν = ν :=
  sectionH1_zHatReduction_invariant_of_pos p π s hs J (Fact.out : p.Prime).pos d hInv

/-- Reduction of the supplied cyclic-square evaluation character transforms
by the inverse reduced character. The section, character and reduction
are exactly the supplied maps. -/
theorem sectionH1_reducedCharacter_action
    (χ : T ⧸ J →* (ZMod p)ˣ) (β : T →* (ZMod (p ^ 2))ˣ)
    (hβ : ∀ t, ZMod.unitsMap (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (β t) =
      χ (QuotientGroup.mk' J t))
    (z : ContinuousH1ZMod (p := p ^ 2) (G := J.comap π.toMonoidHom))
    (hAct : ∀ (t : T) (x : J.comap π.toMonoidHom),
      z (Additive.ofMul (MulAut.conjNormal (s t) x)) =
        (β t : ZMod (p ^ 2)) * z (Additive.ofMul x)) :
    let w := reduceZModCharacter (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) z
    ∀ δ, sectionConjugationH1 p π s hs J δ w = (↑((χ δ)⁻¹) : ZMod p) • w := by
  intro w δ
  obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective J δ
  let H := ContinuousH1ZMod (p := p) (G := J.comap π.toMonoidHom)
  let red := ZMod.castHom (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)) (ZMod p)
  have hRed (u : T) : red (β u : ZMod (p ^ 2)) =
      (χ (QuotientGroup.mk' J u) : ZMod p) := congrArg Units.val (hβ u)
  apply ContinuousAddMonoidHom.ext
  intro x
  have h := sectionConjugationH1_apply p π s hs J t w x.toMul
  apply h.trans
  let ev : H →ₗ[ZMod p] ZMod p :=
    ({ toFun := fun c : H => c x
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : H →+ ZMod p).toZModLinearMap p
  have hsmul : (((↑((χ (QuotientGroup.mk' J t))⁻¹) : ZMod p) • w) x) =
      (↑((χ (QuotientGroup.mk' J t))⁻¹) : ZMod p) * w x := ev.map_smul _ _
  rw [hsmul]
  change red (z (Additive.ofMul (MulAut.conjNormal (s t⁻¹) x.toMul))) =
    (↑((χ (QuotientGroup.mk' J t))⁻¹) : ZMod p) * red (z x)
  rw [hAct t⁻¹, map_mul, hRed t⁻¹, map_inv (QuotientGroup.mk' J), map_inv χ]
  rfl

end JannsenWingberg.Arithmetic
