/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer
public import Nyll.JannsenWingberg.Lifting.InvariantLayerDual
public import Nyll.JannsenWingberg.Arithmetic.WildCyclotomicOrientation
import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates

/-! # The invariant Kummer dual of two lower central layers -/

public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open CategoryTheory TopRep ClassFieldTheory.Brauer
open SchemeTheory ArithmeticTame CyclotomicMarking LowerQCentral
open scoped ContRepresentation

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "R" => ZMod (p ^ 2)
local notation "Mu" => separableMuTopRep Kp (p ^ 2)

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]

local notation "Wild" => padicWildSubgroup p Q

/-- Precomposition by the actual layer quotient is surjective on invariant dual
characters valued in the original p²-th roots of unity.
The action formula on the two-layer coefficient is required only on wild inertia. -/
theorem surjective_padicTwoLayerDualPullback_invariants {W : Type*} [Group W] {j : ℕ}
    (hp : Odd p) (hj : 1 ≤ j) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (ψ : Wild →* W ⧸ term (G := W) p 1) (hψ : Function.Surjective ψ)
    {A B : TopRep ℤ Gp} (q : B ⟶ A)
    (eA : Additive (Layer (G := W) p j) ≃+ A)
    (eB : Additive (TwoLayers (G := W) p j) ≃+ B)
    (hq : ∀ x : term (G := W) p j,
      q (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eA (Additive.ofMul (QuotientGroup.mk' _ x)))
    (hB : ∀ (g : Wild) c, ψ g = QuotientGroup.mk' (term p 1) c → ∀ x : term (G := W) p j,
      B.ρ g.val (eB (Additive.ofMul (QuotientGroup.mk' _ x))) =
        eB (Additive.ofMul (QuotientGroup.mk' _ (MulAut.conjNormal c x)))) :
    Function.Surjective ((TopRep.invariantsFunctor ℤ Gp).map
      (discreteLinearDualPullback Mu q)).hom := by
  let : NeZero (p ^ 2) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let e := separableMuCoordinates Kp (p ^ 2) hζ
  exact surjective_layerDualPullback_invariants hp hj (Wild).subtype ψ hψ
    (padicWildCyclotomicOrientation Q hζ) (padicWildCyclotomicOrientation_sub_one Q hζ)
    (exists_padicWildCyclotomicOrientation_eq_one_sub Q hζ) Mu q e
    (fun g x => separableMuCoordinates_equivariant Kp (p ^ 2) hζ g.val _
      (padicPrimeSquareCyclotomicCharacter_spec hζ g.val) x) eA eB hq hB

end JannsenWingberg.Arithmetic
