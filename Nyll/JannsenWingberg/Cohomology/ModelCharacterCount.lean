/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelCharacterBound
public import Nyll.JannsenWingberg.Cohomology.ModelOpenCharacters

/-!
# The mod-p character count of the model

On an open inverse image of the tame projection, the two scalar directions and the
regular wild direction give the character count of the marked model.
-/

@[expose] public section

namespace JannsenWingberg.Model

open ProCGroups.ProC

/-- The model has `p ^ ([T : J] + 2)` mod-`p` characters over an open tame subgroup
through which the finite Teichmüller character factors. -/
theorem card_openTamePreimage_characters (p : ℕ) [Fact p.Prime] (hp : 2 < p) (h : ℤ_[p]ˣ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier p))
    (χ : TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p)) →* ℤ_[p]ˣ)
    (hχσ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.tau p)) = h)
    (hh : h ^ (p - 1) = 1) :
    Nat.card (↥((J : Subgroup _).comap (tameProjection p h).toMonoidHom) →ₜ*
      Multiplicative (ZMod p)) = p ^ ((J : Subgroup (TamePresentation.Carrier p)).index + 2) := by
  let P := (tameProjection p h).toMonoidHom.ker
  let Δ := TamePresentation.Carrier p ⧸ (J : Subgroup (TamePresentation.Carrier p))
  let q := QuotientGroup.mk' (J : Subgroup (TamePresentation.Carrier p))
  let κ := OpenNormalSubgroup.quotientProj J
  have hκ : Function.Surjective κ := QuotientGroup.mk'_surjective _
  have hCoeff (n : ℕ) (hn : n = p ^ 1) :
      Nat.card {ψ : P →ₜ* (Δ → Multiplicative (ZMod n)) //
        ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
          ψ (tameAction p h t x) δ = ψ x (δ * q t)} = p ^ (Nat.card Δ + 1) := by
    subst n
    exact card_wildRightTranslationCharacters p h hp κ hκ χ hχσ hχτ hh
  rw [card_openTamePreimage_characters_eq p h J]
  change p * Nat.card {ψ : P →ₜ* (Δ → Multiplicative (ZMod p)) //
      ∀ (t : TamePresentation.Carrier p) (x : P) (δ : Δ),
        ψ (tameAction p h t x) δ = ψ x (δ * q t)} = p ^ (Nat.card Δ + 2)
  rw [hCoeff p (pow_one p).symm, show Nat.card Δ + 2 = (Nat.card Δ + 1) + 1 from rfl,
    pow_succ' p (Nat.card Δ + 1)]

end JannsenWingberg.Model

namespace JannsenWingberg.FiniteExtensionModel

open ProCGroups.ProC

/-- The full finite-extension presentation has two scalar integral coordinates and
`n` regular coordinates over an open subgroup of its specified tame quotient. -/
theorem card_integral_openTamePreimage_characters
    (p : ℕ) [Fact p.Prime] (hp : 2 < p) (f n s : ℕ) (hf : 0 < f)
    (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))
    (χ : TamePresentation.Carrier (p ^ f) ⧸ (J : Subgroup _) →* (ZMod (p ^ s))ˣ)
    (hχσ : (χ (OpenNormalSubgroup.quotientProj J (TamePresentation.sigma (p ^ f))) :
        ZMod (p ^ s)) = PadicInt.toZModPow s (g : ℤ_[p]))
    (hχτ : χ (OpenNormalSubgroup.quotientProj J (TamePresentation.tau (p ^ f))) ^
      (p - 1) = 1)
    (hβ : ∀ j : ℕ, PadicInt.toZModPow s
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑((χ (OpenNormalSubgroup.quotientProj J (TamePresentation.tau (p ^ f))))⁻¹) :
          ZMod (p ^ s)) ^ j) :
    Nat.card (↥((J : Subgroup _).comap
        (tameProjection p f n s g β a b hf).toMonoidHom) →ₜ*
      Multiplicative (ZMod (p ^ s))) =
      (p ^ s) ^ (n * (J : Subgroup (TamePresentation.Carrier (p ^ f))).index + 2) := by
  let P := (tameProjection p f n s g β a b hf).toMonoidHom.ker
  let Δ := TamePresentation.Carrier (p ^ f) ⧸ (J : Subgroup _)
  let κ : TamePresentation.Carrier (p ^ f) →ₜ* Δ := OpenNormalSubgroup.quotientProj J
  let W := {ψ : P →ₜ* (Δ → Multiplicative (ZMod (p ^ s))) //
    ∀ (t : TamePresentation.Carrier (p ^ f)) (x : P) (δ : Δ),
      ψ (MulAut.conjNormal (tameSection p f n s g β a b t) x) δ = ψ x (δ * κ t)}
  have hκ : Function.Surjective κ := OpenNormalSubgroup.quotientProj_surjective J
  have actualWildSupplier := card_integral_wildRightTranslationCharacters
    (Δ := Δ) p hp f n s hf g β a b κ hκ χ hχσ hχτ hβ
  have hWild : Nat.card W = (p ^ s) ^ (n * Nat.card Δ + 1) := actualWildSupplier
  calc
    _ = (p ^ s) * Nat.card W :=
      card_integral_openTamePreimage_characters_eq p f n s s hf g β a b J
    _ = (p ^ s) * (p ^ s) ^ (n * Nat.card Δ + 1) :=
      congrArg ((p ^ s) * ·) hWild
    _ = (p ^ s) ^ (n * (J : Subgroup (TamePresentation.Carrier (p ^ f))).index + 2) :=
      (pow_succ' (p ^ s) (n * Nat.card Δ + 1)).symm

end JannsenWingberg.FiniteExtensionModel
