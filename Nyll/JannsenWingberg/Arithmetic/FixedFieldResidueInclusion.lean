/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Infinite.WeilRestriction

/-! # Residue degree under the actual open fixed-field equivalence -/

public section

open ClassFieldTheory.Brauer ClassFormation KummerTheory LocalClassFieldTheory LocalFieldTheory
open ProCGroups
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)

section Intrinsic

attribute [local instance] finiteFixedFieldFiniteDimensional finiteFixedFieldNormedField
  finiteFixedFieldValuativeRel finiteFixedFieldLocalField finiteFixedFieldSeparableClosureAlgebra

private theorem localFixedFieldAbsoluteInclusion_inertia (H : FiniteAbstractField Γ)
    (d : SeparableClosure (finiteFixedField K H) ≃ₐ[finiteFixedField K H] Ω)
    (σ : Gal(SeparableClosure (finiteFixedField K H)/(finiteFixedField K H)))
    (hσ : localResidueDegree (finiteFixedField K H) σ = 1) :
    localResidueDegree K (localFixedFieldAbsoluteInclusion K H d σ) = 1 := by
  apply Multiplicative.toAdd.injective
  have h := localFixedFieldAbsoluteInclusion_residueDegree K H d σ
  exact h.trans ((congrArg ((H.residueDegree (localResidueDatum K) : ℕ) • ·)
    (congrArg Multiplicative.toAdd hσ)).trans (nsmul_zero _))

end Intrinsic

/-- The canonical absolute group equivalence for an open fixed field sends
intrinsic inertia into the original local inertia. -/
theorem fixedFieldAbsoluteEquiv_localResidueDegree_eq_one (U : OpenSubgroup Γ) :
    let E := IntermediateField.fixedField U.toSubgroup
    ∀ (hFinite : FiniteDimensional K E) (hFix : E.fixingSubgroup = U.toSubgroup),
      letI : FiniteDimensional K E := hFinite
      letI : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
      letI : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
      letI : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
      letI : SMul E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra.toSMul
      ∀ σ : Gal(SeparableClosure E/E), localResidueDegree E σ = 1 →
        localResidueDegree K (fixedFieldAbsoluteEquiv K U E hFix σ : Γ) = 1 := by
  intro E hFinite hFix σ hσ
  let : FiniteDimensional K E := hFinite
  let : NontriviallyNormedField E := finiteExtensionSpectralNormedField K E
  let : ValuativeRel E := finiteExtensionSpectralValuativeRel K E
  let : IsNonarchimedeanLocalField E := finiteExtensionSpectralIsNonarchimedeanLocalField K E
  let H : FiniteAbstractField Γ :=
    { field := ⟨U.toSubgroup, U.isClosed⟩
      finite := by
        apply Nat.finite_of_card_ne_zero
        change U.toSubgroup.relIndex (⊤ : Subgroup Γ) ≠ 0
        rw [Subgroup.relIndex_top_right, ← hFix,
          ← IntermediateField.finrank_eq_fixingSubgroup_index Ω E]
        exact (Module.finrank_pos (R := K) (M := E)).ne' }
  let alg : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : SMul E (SeparableClosure E) := alg.toSMul
  obtain ⟨d, hd⟩ := exists_fixedFieldAbsoluteEquiv_commutes K U E hFix
  let A := fixedFieldAbsoluteEquiv K U E hFix
  have hAct : localFixedFieldAbsoluteInclusion K H d.symm σ = (A σ : Γ) := by
    apply AlgEquiv.ext
    intro x
    apply d.injective
    change d (d.symm (σ (d x))) = d ((A σ : Γ) x)
    rw [d.apply_symm_apply, hd]
  exact (congrArg (localResidueDegree K) hAct).symm.trans
    (localFixedFieldAbsoluteInclusion_inertia K H d.symm σ hσ)

end JannsenWingberg.Arithmetic
