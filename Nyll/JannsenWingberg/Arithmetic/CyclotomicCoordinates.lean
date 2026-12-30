/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Nyll.ClassFieldTheory.Algebra.Brauer.Kummer

/-! # Primitive-root coordinates on the original Kummer coefficient -/

@[expose] public section

noncomputable section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory.Brauer
open scoped ContRepresentation

universe u

variable (K : Type u) [Field K] (n : ℕ)

local notation "Ω" => SeparableClosure K
local notation "Mu" => separableMuTopRep K n

private def muValue (m : Mu) : Ω :=
  ((show Additive Ωˣ from m.val).toMul : Ω)

private theorem muValue_injective : Function.Injective (muValue K n) := by
  intro a b h
  apply Subtype.ext
  apply Additive.toMul.injective
  exact Units.ext h

/-- The specified primitive root gives additive coordinates on the actual Kummer coefficient. -/
def separableMuCoordinates [NeZero n] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n) :
    ZMod n ≃+ Mu := by
  let hζU := hζ.isUnit_unit' (NeZero.ne n)
  let e : Additive (rootsOfUnity n Ω) ≃+ Mu :=
    { toFun := fun x => ⟨Additive.ofMul x.toMul.val, congrArg Additive.ofMul x.toMul.property⟩
      invFun := fun x => Additive.ofMul
        ⟨(show Additive Ωˣ from x.val).toMul, congrArg Additive.toMul x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact hζU.zmodEquivZPowers.trans ((MulEquiv.subgroupCongr hζU.zpowers_eq).toAdditive.trans e)

/-- A root coefficient in primitive-root coordinates is the corresponding power
of the given root in the field. -/
theorem separableMuCoordinates_apply_coe [NeZero n] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    (x : ZMod n) :
    (((show Additive Ωˣ from (separableMuCoordinates K n hζ x).val).toMul : Ωˣ) : Ω) =
      ζ ^ x.val := by
  let e := separableMuCoordinates K n hζ
  let z := (hζ.isUnit (NeZero.ne n)).unit'
  let hz : IsPrimitiveRoot z n := hζ.isUnit_unit' (NeZero.ne n)
  change muValue K n (e x) = _
  calc
    muValue K n (e x) = muValue K n (e (x.val : ZMod n)) :=
      congrArg (fun t : ZMod n => muValue K n (e t)) (ZMod.natCast_zmod_val x).symm
    _ = ζ ^ x.val :=
      congrArg (fun t : Additive (Subgroup.zpowers z) => (t.toMul.val : Ω))
        (hz.zmodEquivZPowers_apply_natCast x.val)

/-- If the Galois element acts on the specified root by the given exponent, it acts
by multiplication by that residue class in the Kummer coordinates. -/
theorem separableMuCoordinates_equivariant [NeZero n] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    (g : Gal(Ω/K)) (u : ZMod n) (hu : g ζ = ζ ^ u.val) (x : ZMod n) :
    separableMuCoordinates K n hζ (u • x) =
      (Mu).ρ g (separableMuCoordinates K n hζ x) := by
  let e := separableMuCoordinates K n hζ
  have hValue : muValue K n (e x) = ζ ^ x.val :=
    separableMuCoordinates_apply_coe K n hζ x
  have hsmul : u • x = u.val • x := by
    change u * x = u.val • x
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  apply muValue_injective K n
  change muValue K n (e (u • x)) = g (muValue K n (e x))
  rw [hsmul, map_nsmul]
  change muValue K n (e x) ^ u.val = g (muValue K n (e x))
  rw [hValue, map_pow, hu, pow_right_comm]

end JannsenWingberg.Arithmetic
