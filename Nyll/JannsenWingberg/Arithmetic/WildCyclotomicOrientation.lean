/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicSection
public import Nyll.JannsenWingberg.Lifting.TwoLayerCharacter
import Mathlib.Tactic.Ring

/-!
# Wild cyclotomic orientation in the two-layer argument

The actual action on `p²`-th roots restricts to principal units on wild inertia.
This gives the scalar orientation used to factor equivariant characters through
one lower `p`-central layer for a fixed arithmetic quotient marking.
-/

public section

noncomputable section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame LowerQCentral SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "R" => ZMod (p ^ 2)
local notation "modulusDvd" => dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)
local notation "reduce" => ZMod.unitsMap modulusDvd

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]
variable {ζ : SeparableClosure ℚ_[p]}

local notation "P" => padicWildSubgroup p Q

/-- The actual finite cyclotomic action restricted to original wild inertia. -/
abbrev padicWildCyclotomicOrientation (hζ : IsPrimitiveRoot ζ (p ^ 2)) : P →* Rˣ :=
  (padicPrimeSquareCyclotomicCharacter hζ).toMonoidHom.comp (P).subtype

/-- Each wild cyclotomic scalar differs from one by a multiple of `p`. -/
theorem padicWildCyclotomicOrientation_sub_one (hζ : IsPrimitiveRoot ζ (p ^ 2)) (g : P) :
    ∃ k : R, (padicWildCyclotomicOrientation Q hζ g : R) - 1 = k * (p : R) := by
  let θ := padicWildCyclotomicOrientation Q hζ
  let a : R := (θ g : R) - 1
  let r := ZMod.castHom modulusDvd (ZMod p)
  have hmap : θ g ∈ (P).map (padicPrimeSquareCyclotomicCharacter hζ).toMonoidHom :=
    ⟨g.val, g.property, rfl⟩
  rw [padicWild_image_primeSquareCyclotomicCharacter] at hmap
  have hθ : reduce (θ g) = 1 := MonoidHom.mem_ker.mp hmap
  have hred : r (θ g : R) = 1 :=
    congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hθ
  have ha : (a.val : ZMod p) = 0 := calc
    (a.val : ZMod p) = r a := ZMod.natCast_val a
    _ = 0 := by
      change r ((θ g : R) - 1) = 0
      rw [map_sub, hred, map_one, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff a.val p).mp ha
  refine ⟨(k : R), ?_⟩
  change a = (k : R) * (p : R)
  calc
    a = (a.val : R) := (ZMod.natCast_zmod_val a).symm
    _ = (k : R) * (p : R) := by rw [hk, Nat.cast_mul, mul_comm]

/-- Original wild inertia contains an element whose finite cyclotomic scalar is `1 - p`. -/
theorem exists_padicWildCyclotomicOrientation_eq_one_sub (hζ : IsPrimitiveRoot ζ (p ^ 2)) :
    ∃ g : P, (padicWildCyclotomicOrientation Q hζ g : R) = 1 - (p : R) := by
  have hsq : (p : R) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (p ^ 2)
  have hmul : (1 - (p : R)) * (1 + (p : R)) = 1 := calc
    (1 - (p : R)) * (1 + (p : R)) = 1 - (p : R) ^ 2 := by ring
    _ = 1 := by rw [hsq, sub_zero]
  let u : Rˣ := Units.mkOfMulEqOne (1 - (p : R)) (1 + (p : R)) hmul
  have hu : u ∈ (reduce).ker := by
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change ZMod.castHom modulusDvd (ZMod p) (1 - (p : R)) = 1
    rw [map_sub, map_one, map_natCast, ZMod.natCast_self, sub_zero]
  rw [← padicWild_image_primeSquareCyclotomicCharacter Q hζ] at hu
  obtain ⟨g, hg, hgu⟩ := hu
  exact ⟨⟨g, hg⟩, congrArg (fun x : Rˣ => (x : R)) hgu⟩

/-- For a fixed quotient marking of actual wild inertia, an equivariant character valued in
`ZMod (p²)` factors uniquely through the first of two adjacent lower `p`-central layers. -/
theorem padicWild_twistedCharacter_factors {C : Type*} [Group C] {j : ℕ}
    (hp : Odd p) (hj : 1 ≤ j) (hζ : IsPrimitiveRoot ζ (p ^ 2))
    (ψ : P →* C ⧸ term (G := C) p 1) (hψ : Function.Surjective ψ)
    (f : Additive (TwoLayers (G := C) p j) →+ R)
    (hf : ∀ g c, ψ g = QuotientGroup.mk' (term p 1) c → ∀ x : term (G := C) p j,
      characterOnTerm f (Additive.ofMul (MulAut.conjNormal c x)) =
        (padicWildCyclotomicOrientation Q hζ g : R) • characterOnTerm f (Additive.ofMul x)) :
    let N := (term (G := C) p (j + 1)).subgroupOf (term (G := C) p j)
    ∃! φ : Additive (Layer (G := C) p j) →+ R,
      (∀ x : term (G := C) p j,
        φ (Additive.ofMul (QuotientGroup.mk' N x)) = characterOnTerm f (Additive.ofMul x)) ∧
      (∀ g c, ψ g = QuotientGroup.mk' (term p 1) c → ∀ x : term (G := C) p j,
        φ (Additive.ofMul (QuotientGroup.mk' N (MulAut.conjNormal c x))) =
          (padicWildCyclotomicOrientation Q hζ g : R) •
            φ (Additive.ofMul (QuotientGroup.mk' N x))) :=
  twistedCharacter_factors hp hj ψ hψ (padicWildCyclotomicOrientation Q hζ)
    (padicWildCyclotomicOrientation_sub_one Q hζ)
    (exists_padicWildCyclotomicOrientation_eq_one_sub Q hζ) f hf

end JannsenWingberg.CyclotomicMarking
