/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CofinalCharacterDimension
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.JannsenWingberg.Tame.TamePresentation

/-! # Arithmetic character counts over the marked tame presentation -/

@[expose] public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p]))
local notation "T" => TamePresentation.Carrier p

/-- A comparison with the actual tame quotient preserves the arithmetic character count
over an open normal subgroup in the marked mod-`p` cyclotomic kernel. -/
theorem card_markedPreimageCharacters (Q : Ideal B) [Q.IsMaximal]
    (e : T ≃ₜ* PadicTameQuotient p Q) {ζ : SeparableClosure ℚ_[p]} (hζ : IsPrimitiveRoot ζ p)
    (J : OpenNormalSubgroup T)
    (hJ : J.toSubgroup ≤ ((padicTameModCyclotomicCharacter Q hζ).comp
      (ContinuousMonoidHom.toContinuousMonoidHom e)).toMonoidHom.ker) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (padicTameProjection p Q)
    Nat.card (markedPreimage π J →ₜ* Multiplicative (ZMod p)) = p ^ (J.toSubgroup.index + 2) := by
  let J' := J.toOpenSubgroup.comap e.symm.toMonoidHom e.symm.continuous
  have hJ' : J'.toSubgroup ≤ (padicTameModCyclotomicCharacter Q hζ).toMonoidHom.ker := by
    intro x hx
    have hx' : e.symm x ∈ J.toSubgroup := hx
    have h := MonoidHom.mem_ker.mp (hJ hx')
    change padicTameModCyclotomicCharacter Q hζ (e (e.symm x)) = 1 at h
    apply MonoidHom.mem_ker.mpr
    change padicTameModCyclotomicCharacter Q hζ x = 1
    rwa [e.apply_symm_apply] at h
  have hIndex : J'.toSubgroup.index = J.toSubgroup.index :=
    Subgroup.index_comap_of_surjective J.toSubgroup e.symm.surjective
  change Nat.card ((J'.comap (padicTameProjection p Q).toMonoidHom
    (padicTameProjection p Q).continuous) →ₜ* Multiplicative (ZMod p)) = _
  rw [card_tamePreimageCharacters p Q hζ J' hJ', hIndex]

end JannsenWingberg.Arithmetic
