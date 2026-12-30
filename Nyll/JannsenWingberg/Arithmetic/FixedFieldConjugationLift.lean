/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.OpenLocalTateCoefficients
public import Nyll.GaloisCohomology.Kummer.Concrete.SemilinearConjugation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.KummerConjugation
public import Mathlib.FieldTheory.Normal.Defs

/-! # Semilinear conjugation through the original fixed-field comparison -/

public section

namespace JannsenWingberg.Arithmetic.FixedFieldConjugation

open ClassFieldTheory.Brauer KummerTheory ProCGroups.ProC

universe u

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Γ" => Gal(Ω/K)

local instance : IsTopologicalGroup Γ :=
  inferInstanceAs (IsTopologicalGroup (InfiniteGalois.profiniteGalGrp K Ω))

/-- Evaluation of inverse conjugation through the given closure comparison,
retaining the supplied field maps and their pointwise compatibility. -/
private theorem conjugationLift_commutes_of_comparison
    {K₀ E₀ Ω₀ Ω₁ : Type*} [Field K₀] [Field E₀] [Field Ω₀] [Field Ω₁]
    [Algebra K₀ Ω₀] [Algebra E₀ Ω₀] [Algebra E₀ Ω₁]
    (U : Subgroup Gal(Ω₀/K₀)) [U.Normal] (g : Gal(Ω₀/K₀))
    (f : Gal(Ω₁/E₀) → U) (j : Ω₀ ≃ₐ[E₀] Ω₁)
    (hj : ∀ (σ : Gal(Ω₁/E₀)) (x : Ω₀), j ((f σ : Gal(Ω₀/K₀)) x) = σ (j x))
    (τ : E₀ ≃+* E₀) :
    let l := j.symm.toRingEquiv.trans (g.toRingEquiv.trans j.toRingEquiv)
    ∀ (hl : ∀ y : E₀, l (algebraMap E₀ Ω₁ y) = algebraMap E₀ Ω₁ (τ y))
      (σ : Gal(Ω₁/E₀)),
      f ((semilinearGaloisConjugateEquiv τ l hl).symm σ) =
        MulAut.conjNormal g⁻¹ (f σ) := by
  intro l hl
  let d := semilinearGaloisConjugateEquiv τ l hl
  let c : MulAut U := MulAut.conjNormal g
  have hc (σ : Gal(Ω₁/E₀)) : f (d σ) = c (f σ) := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro y
    apply j.injective
    rw [hj]
    change d σ (j y) = j (g ((f σ : Gal(Ω₀/K₀)) (g⁻¹ y)))
    rw [semilinearGaloisConjugateEquiv_apply, semilinearGaloisConjugate_apply]
    change j (g (j.symm (σ (j (g⁻¹ (j.symm (j y))))))) = _
    rw [j.symm_apply_apply, ← hj, j.symm_apply_apply]
  intro σ
  have h := congrArg c.symm (hc (d.symm σ))
  rw [d.apply_symm_apply, c.symm_apply_apply] at h
  have hInv : c.symm = (MulAut.conjNormal g⁻¹ : MulAut U) := by
    change (MulAut.conjNormal g : MulAut U)⁻¹ = _
    rw [map_inv]
  rw [hInv] at h
  exact h.symm

/-- A semilinear lift to the chosen separable closure realizes inverse
conjugation through the same fixed-field absolute Galois equivalence. -/
theorem exists_fixedFieldConjugationLift (U : OpenNormalSubgroup Γ)
    (E : IntermediateField K Ω) [FiniteDimensional K E] [Normal K E]
    (hFix : E.fixingSubgroup = U.toSubgroup) (g : Γ) :
    let f := fixedFieldAbsoluteEquiv K U.toOpenSubgroup E hFix
    let τ := (AlgEquiv.restrictNormalHom E g).toRingEquiv
    ∃ (l : SeparableClosure E ≃+* SeparableClosure E)
      (hl : ∀ y : E, l (algebraMap E (SeparableClosure E) y) =
        algebraMap E (SeparableClosure E) (τ y)),
      ∀ σ, f (separableKummerConjugationPullback E τ l hl σ) =
        MulAut.conjNormal g⁻¹ (f σ) := by
  intro f τ
  let alg : Algebra E (SeparableClosure E) := (separableClosure E (AlgebraicClosure E)).algebra
  let : SMul E (SeparableClosure E) := alg.toSMul
  obtain ⟨j, hj⟩ := exists_fixedFieldAbsoluteEquiv_commutes K U.toOpenSubgroup E hFix
  let l := j.symm.toRingEquiv.trans (g.toRingEquiv.trans j.toRingEquiv)
  have hl (y : E) : l (algebraMap E (SeparableClosure E) y) =
      algebraMap E (SeparableClosure E) (τ y) := by
    change j (g (j.symm (algebraMap E (SeparableClosure E) y))) = _
    rw [j.symm.commutes, ← g.restrictNormal_commutes, j.commutes]
    rfl
  refine ⟨l, hl, ?_⟩
  exact conjugationLift_commutes_of_comparison U.toSubgroup g (fun σ => f σ) j hj τ hl

end JannsenWingberg.Arithmetic.FixedFieldConjugation
