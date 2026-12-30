/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.GroupTheory.Index
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking
public import Nyll.JannsenWingberg.Arithmetic.OpenGaloisCharacter
public import Nyll.JannsenWingberg.Arithmetic.PadicCharacterDegree
public import Nyll.JannsenWingberg.Arithmetic.PadicPowerClassCardinality
public import Nyll.GaloisCohomology.Kummer.Concrete.AbsoluteKummerH1

/-!
# Arithmetic characters on the cofinal tame preimages

The fixed field of an actual open preimage has the tame index as its degree. Triviality
of the cyclotomic character on the tame subgroup puts a primitive `p`-th root in this
field, so the Kummer count applies to the original open subgroup.
-/

@[expose] public section

namespace JannsenWingberg.Arithmetic

open CategoryTheory SchemeTheory EtaleFundamentalGroups.Inertia
open ClassFieldTower.Martinet.Shafarevich
open LocalFieldTheory LocalFieldTheory.DiscreteValuationField.Examples.Qp
open ArithmeticTame CyclotomicMarking

variable (p : ℕ) [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]
local notation "Gp" => Gal(Ωp/Kp)
local notation "Ap" => ℤ_[p]
local notation "B" => CommAlgCat.carrier (normalizationCommAlgCat Ap Ωp)

/-- On an actual open subgroup of the absolute Galois group of a finite p-adic
extension, a fixed primitive root gives the full prime-power character count.
The degree uses the original p-adic algebra and the actual subgroup index. -/
theorem card_padicFiniteExtension_openCharacters_of_fixed_primitiveRoot
    (K : Type*) [Field K] [Algebra Kp K] [FiniteDimensional Kp K]
    (U : OpenSubgroup Gal(SeparableClosure K/K)) (s : ℕ)
    {ζ : SeparableClosure K} (hζ : IsPrimitiveRoot ζ (p ^ s))
    (hFixed : ∀ g : U, (g : Gal(SeparableClosure K/K)) ζ = ζ) :
    Nat.card (U →ₜ* Multiplicative (ZMod (p ^ s))) =
      (p ^ s) ^ (Module.finrank Kp K * U.toSubgroup.index + 2) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap Kp K).injective
  obtain ⟨E, hFinite, _, hIndex, hRoots, ⟨e⟩⟩ :=
    exists_open_fixedField_of_fixed_primitiveRoot K U
      (pow_pos (Fact.out : p.Prime).pos s) hζ hFixed
  let : FiniteDimensional K E := hFinite
  let : FiniteDimensional Kp E := FiniteDimensional.trans Kp K E
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField Kp E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel Kp E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField Kp E
  let : Valuation.HasExtension (ValuativeRel.valuation Kp) (ValuativeRel.valuation E) :=
    finiteExtensionSpectralValuation_hasExtension Kp E
  obtain ⟨ζE, hζE⟩ := hRoots
  let q : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
  let eKummer := absoluteKummerContinuousZModCharacterEquiv E q ⟨ζE, hζE⟩
  have hPowerCard := card_padicFiniteExtension_primePowerClasses p E s
    ((mem_primitiveRoots (pow_pos (Fact.out : p.Prime).pos s)).mp hζE)
  have hDegree : Module.finrank Kp E = Module.finrank Kp K * U.toSubgroup.index := by
    rw [← Module.finrank_mul_finrank Kp K E, hIndex]
  have hCard : Nat.card (Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod (p ^ s))) =
      (p ^ s) ^ (Module.finrank Kp K * U.toSubgroup.index + 2) := by
    exact (Nat.card_congr eKummer.toEquiv.symm).trans
      (hPowerCard.trans (congrArg (fun d => (p ^ s) ^ (d + 2)) hDegree))
  let f : U →ₜ* Field.absoluteGaloisGroup E := ⟨e.toMonoidHom, e.continuous⟩
  let g : Field.absoluteGaloisGroup E →ₜ* U := ⟨e.symm.toMonoidHom, e.symm.continuous⟩
  let eχ : (U →ₜ* Multiplicative (ZMod (p ^ s))) ≃
      (Field.absoluteGaloisGroup E →ₜ* Multiplicative (ZMod (p ^ s))) :=
    { toFun := fun χ => χ.comp g
      invFun := fun χ => χ.comp f
      left_inv := by
        intro χ
        apply ContinuousMonoidHom.ext
        intro x
        change χ (e.symm (e x)) = χ x
        rw [e.symm_apply_apply]
      right_inv := by
        intro χ
        apply ContinuousMonoidHom.ext
        intro x
        change χ (e (e.symm x)) = χ x
        rw [e.apply_symm_apply] }
  exact (Nat.card_congr eχ).trans hCard

/-- A fixed primitive root gives the exact mod-`p` character count on an actual open
subgroup of the absolute Galois group. -/
theorem card_openCharacters_of_fixed_primitiveRoot (U : OpenSubgroup Gp)
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p)
    (hFixed : ∀ g : U, (g : Gp) ζ = ζ) :
    Nat.card (U →ₜ* Multiplicative (ZMod p)) = p ^ (U.toSubgroup.index + 2) := by
  have h := card_padicFiniteExtension_openCharacters_of_fixed_primitiveRoot p Kp U 1
    (by simpa only [pow_one] using hζ) hFixed
  have hCoefficient : Nat.card (U →ₜ* Multiplicative (ZMod (p ^ 1))) =
      Nat.card (U →ₜ* Multiplicative (ZMod p)) :=
    congrArg (fun q : ℕ => Nat.card (U →ₜ* Multiplicative (ZMod q))) (pow_one p)
  apply hCoefficient.symm.trans
  simpa only [pow_one, Module.finrank_self, one_mul] using h

/-- On the preimage of a tame open subgroup in the mod-`p` cyclotomic kernel,
the actual arithmetic character count is `p` to the power of its tame index plus two. -/
theorem card_tamePreimageCharacters (Q : Ideal B) [Q.IsMaximal]
    {ζ : Ωp} (hζ : IsPrimitiveRoot ζ p) (J : OpenSubgroup (PadicTameQuotient p Q))
    (hJ : J.toSubgroup ≤ (padicTameModCyclotomicCharacter Q hζ).toMonoidHom.ker) :
    let U := J.comap (padicTameProjection p Q).toMonoidHom (padicTameProjection p Q).continuous
    Nat.card (U →ₜ* Multiplicative (ZMod p)) = p ^ (J.toSubgroup.index + 2) := by
  intro U
  have hIndex : U.toSubgroup.index = J.toSubgroup.index :=
    Subgroup.index_comap_of_surjective J.toSubgroup (padicTameProjection_surjective p Q)
  rw [← hIndex]
  apply card_openCharacters_of_fixed_primitiveRoot p U hζ
  intro σ
  have hχ : padicModCyclotomicCharacter hζ σ.val = 1 := by
    rw [← padicTameModCyclotomicCharacter_projection Q hζ]
    exact MonoidHom.mem_ker.mp (hJ
      (show padicTameProjection p Q σ.val ∈ J.toSubgroup from σ.property))
  rw [padicModCyclotomicCharacter_spec hζ, hχ, Units.val_one,
    ZMod.val_one'' (Fact.out : p.Prime).ne_one, pow_one]

end JannsenWingberg.Arithmetic
