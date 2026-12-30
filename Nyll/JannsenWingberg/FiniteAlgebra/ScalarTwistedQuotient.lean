/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Image filtrations under a scalar-twisted linear equivalence -/

public section

namespace Subrepresentation

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

private def scalarTwistedImage {ρ : Representation R G V} {σ : Representation R G W}
    (χ : G →* Rˣ) (e : V ≃ₗ[R] W)
    (he : ∀ g x, e (ρ g x) = (χ g : R) • σ g (e x)) (P : Subrepresentation ρ) :
    Subrepresentation σ where
  toSubmodule := P.toSubmodule.map e.toLinearMap
  apply_mem_toSubmodule g := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨(↑((χ g)⁻¹) : R) • ρ g x, P.toSubmodule.smul_mem _
      (P.apply_mem_toSubmodule g hx), ?_⟩
    change e ((↑((χ g)⁻¹) : R) • ρ g x) = σ g (e x)
    rw [map_smul, he, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- A linear equivalence intertwining two actions up to a scalar character
transfers a subrepresentation interval with its original scalar twist. -/
theorem exists_scalarTwistedQuotientEquiv
    (ρ : Representation R G V) (σ : Representation R G W)
    (χ : G →* Rˣ) (e : V ≃ₗ[R] W)
    (he : ∀ g x, e (ρ g x) = (χ g : R) • σ g (e x))
    (P C : Subrepresentation ρ) (D : Subrepresentation P.toRepresentation)
    (hD : D.toSubmodule = C.toSubmodule.comap P.toSubmodule.subtype) :
    ∃ (P' C' : Subrepresentation σ) (D' : Subrepresentation P'.toRepresentation),
      P'.toSubmodule = P.toSubmodule.map e.toLinearMap ∧
      C'.toSubmodule = C.toSubmodule.map e.toLinearMap ∧
      D'.toSubmodule = C'.toSubmodule.comap P'.toSubmodule.subtype ∧
      ∃ eQ : (P.toSubmodule ⧸ D.toSubmodule) ≃ₗ[R] (P'.toSubmodule ⧸ D'.toSubmodule),
        ∀ g x, eQ (D.quotient g x) = (χ g : R) • D'.quotient g (eQ x) := by
  let P' := scalarTwistedImage χ e he P
  let C' := scalarTwistedImage χ e he C
  let eP : P.toSubmodule ≃ₗ[R] P'.toSubmodule := e.submoduleMap P.toSubmodule
  have heP (g : G) (x : P.toSubmodule) :
      eP (P.toRepresentation g x) = (χ g : R) • P'.toRepresentation g (eP x) :=
    Subtype.ext (he g x.val)
  let D' := scalarTwistedImage χ eP heP D
  have hD' : D'.toSubmodule = C'.toSubmodule.comap P'.toSubmodule.subtype := by
    ext x
    change x ∈ D.toSubmodule.map eP.toLinearMap ↔ x.val ∈ C.toSubmodule.map e.toLinearMap
    rw [Submodule.map_equiv_eq_comap_symm, Submodule.map_equiv_eq_comap_symm, hD]
    change (eP.symm x).val ∈ C.toSubmodule ↔ e.symm x.val ∈ C.toSubmodule
    rw [show (eP.symm x).val = e.symm x.val from e.submoduleMap_symm_apply _ _]
  let eQ := Submodule.Quotient.equiv D.toSubmodule D'.toSubmodule eP rfl
  refine ⟨P', C', D', rfl, rfl, hD', eQ, ?_⟩
  intro g x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective D.toSubmodule x
  have h₁ := congrArg eQ (D.quotient_apply_mk g v)
  have h₂ := congrArg ((χ g : R) • ·) (D'.quotient_apply_mk g (eP v))
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  change D'.toSubmodule.mkQ (eP (P.toRepresentation g v)) =
    (χ g : R) • D'.toSubmodule.mkQ (P'.toRepresentation g (eP v))
  rw [heP, map_smul]

end Subrepresentation
