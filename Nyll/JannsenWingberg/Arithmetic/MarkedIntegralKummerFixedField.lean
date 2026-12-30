/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.MarkedIntegralKummerPowerClass
public import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.JannsenWingberg.Lifting.SectionH1Action
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition

/-! # Constructing the original fixed-field data for the marked Kummer comparison -/

public section

namespace JannsenWingberg.Arithmetic

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC

universe u v

attribute [local instance] continuousH1ZModModule

variable (K : Type u) [Field K] [CharZero K] (n : ℕ+)

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)
local notation "R" => ZMod (n : ℕ)

local instance markedIntegralKummerFixedFieldIsTopologicalGroup : IsTopologicalGroup Γ :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K Ω))

/-- The finite-dimensional and fixing-subgroup facts are constructed from the
original open preimage. The resulting Kummer map retains the given root,
section, finite quotient, and full cyclotomic action at exponent n. -/
theorem exists_markedIntegralKummerFixedField
    {T : Type v} [Group T] [TopologicalSpace T]
    (π : Γ →ₜ* T) (s : T →ₜ* Γ) (hs : π.comp s = ContinuousMonoidHom.id T)
    (J : OpenNormalSubgroup T) (χ : T →* Rˣ) (hJ : J.toSubgroup ≤ χ.ker)
    {ζ : Ω} (hζ : IsPrimitiveRoot ζ (n : ℕ))
    (hAct : ∀ g : Γ, g ζ = ζ ^ (↑(χ (π g)) : R).val) :
    let U := (markedPreimage π J).toOpenSubgroup
    let E := IntermediateField.fixedField U.toSubgroup
    let _ : Module R (Additive (PowerClassGroup E n)) := powerClassZModModule E n
    ∃ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      let _ : FiniteDimensional K E := hFinite
      let alg : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
      let _ : SMul E (SeparableClosure E) := alg.toSMul
      let f := fixedFieldAbsoluteEquiv K U E hFix
      ∃ (ζE : E) (hζE : IsPrimitiveRoot ζE (n : ℕ))
        (gE : (T ⧸ J.toSubgroup) ≃* Gal(E/K))
        (e : Additive (PowerClassGroup E n) ≃ₗ[R] ContinuousH1ZMod (p := n) (G := U)),
        (ζE : Ω) = ζ ∧
        (∀ t : T, gE (QuotientGroup.mk' J.toSubgroup t) =
          AlgEquiv.restrictNormalHom E (s t)) ∧
        (∀ a : Eˣ, integralPrimitiveKummerClass E n hζE
          (continuousH1ZModRestriction (p := n) (ContinuousMonoidHom.ofClass f)
            (e (Additive.ofMul (powerClass E n a)))) =
          separableKummerH1Class E n (Nat.cast_ne_zero.mpr n.pos.ne') a) ∧
        ∀ δ x, e (powerClassRepresentation K E n (gE δ) x) =
          (↑(QuotientGroup.lift J.toSubgroup χ hJ δ) : R) •
            sectionConjugationH1 (n : ℕ) π s hs J.toSubgroup δ (e x) := by
  intro U E instPower
  have hFixed (g : U) : (g : Γ) ζ = ζ := by
    have hg : χ (π (g : Γ)) = 1 := MonoidHom.mem_ker.mp (hJ g.property)
    rw [hAct, hg, Units.val_one, ZMod.val_one_eq_one_mod, hζ.eq_orderOf,
      pow_mod_orderOf, pow_one]
  have hRaw := openFixedField_finite_contains_primitiveRoot K U hζ hFixed
  obtain ⟨hFinite, hFix, _⟩ := hRaw
  refine ⟨hFinite, hFix, ?_⟩
  intro instFinite instAlg instSMul f
  exact exists_markedIntegralKummerPowerClassEquiv K n π s hs J χ hJ hζ hAct hFinite hFix

end JannsenWingberg.Arithmetic
