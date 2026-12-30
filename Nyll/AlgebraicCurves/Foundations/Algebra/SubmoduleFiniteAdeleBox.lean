/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-! # Diagonal lattices in the finite adeles -/

@[expose] public section

open scoped TensorProduct Pointwise
open IsDedekindDomain NumberField

namespace Submodule

variable {D : Type*} [Ring D] [Algebra ℚ D]

local notation "Aℚ" => FiniteAdeleRing (𝓞 ℚ) ℚ
local notation "A" => D ⊗[ℚ] Aℚ

/-- Integral pure tensors generate the box additively. -/
noncomputable def finiteAdeleBox (Λ : Submodule ℤ D) : AddSubgroup A :=
  AddSubgroup.closure (Set.range
    (fun p : Λ × {a : Aℚ // ∀ v : HeightOneSpectrum (𝓞 ℚ), a v ∈ v.adicCompletionIntegers ℚ} =>
      p.1.val ⊗ₜ[ℚ] p.2.val))

/-- Translate an adele on the left and right. -/
noncomputable def shift (g h : Aˣ) : A →+ A :=
  (AddMonoidHom.mulRight (h : A)).comp (AddMonoidHom.mulLeft (g : A))

private theorem undoShift (g h : Aˣ) (x : A) : shift g⁻¹ h⁻¹ (shift g h x) = x := by
  change (↑(g⁻¹) : A) * ((↑g * x) * ↑h) * ↑(h⁻¹) = x
  rw [mul_assoc (↑(g⁻¹) : A), mul_assoc (↑g * x), Units.mul_inv, mul_one, ← mul_assoc,
    Units.inv_mul, one_mul]

/-- An element lies in a two-sided translate precisely when undoing both factors
returns its diagonal image to the integral box. -/
noncomputable def diagonalLattice (Λ : Submodule ℤ D) (g h : Aˣ) : Submodule ℤ D :=
  ((finiteAdeleBox Λ).comap ((shift g⁻¹ h⁻¹).comp
    (Algebra.TensorProduct.includeLeft : D →ₐ[ℚ] A).toRingHom.toAddMonoidHom)).toIntSubmodule

private theorem diagonalCriterion (Λ : Submodule ℤ D) (g h : Aˣ) (z : D) :
    z ∈ diagonalLattice Λ g h ↔ z ⊗ₜ[ℚ] (1 : Aℚ) ∈ (finiteAdeleBox Λ).map (shift g h) := by
  let t : A := z ⊗ₜ[ℚ] (1 : Aℚ)
  change shift g⁻¹ h⁻¹ t ∈ finiteAdeleBox Λ ↔ t ∈ (finiteAdeleBox Λ).map (shift g h)
  constructor
  · intro hz
    exact ⟨_, hz, by simpa only [inv_inv] using undoShift g⁻¹ h⁻¹ t⟩
  · rintro ⟨y, hy, eq⟩
    rw [← eq, undoShift]
    exact hy

/-- The lattice cut out by a left translate of the integral box. -/
noncomputable def ofFiniteIdele (Λ : Submodule ℤ D) (g : Aˣ) : Submodule ℤ D :=
  diagonalLattice Λ g 1

/-- The lattice cut out by conjugation of the integral box. -/
noncomputable def conjByFiniteIdele (Λ : Submodule ℤ D) (g : Aˣ) : Submodule ℤ D :=
  diagonalLattice Λ g g⁻¹

/-- The subgroup preserving the integral box. -/
noncomputable def finiteIdeleStabilizer (Λ : Submodule ℤ D) : Subgroup Aˣ :=
  MulAction.stabilizer Aˣ (finiteAdeleBox Λ : Set A)

variable (D) in
/-- The diagonal map on units. -/
noncomputable def finiteIdeleDiagonal : Dˣ →* Aˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : D →ₐ[ℚ] A).toRingHom.toMonoidHom

@[simp] theorem val_finiteIdeleDiagonal_apply (d : Dˣ) :
    (finiteIdeleDiagonal D d : A) = (d : D) ⊗ₜ[ℚ] (1 : Aℚ) := rfl

theorem mem_ofFiniteIdele_iff (Λ : Submodule ℤ D) (g : Aˣ) (z : D) :
    z ∈ ofFiniteIdele Λ g ↔
      z ⊗ₜ[ℚ] (1 : Aℚ) ∈ (finiteAdeleBox Λ).map (AddMonoidHom.mulLeft (g : A)) := by
  have e : shift g 1 = AddMonoidHom.mulLeft (g : A) := by
    apply AddMonoidHom.ext
    intro x
    exact mul_one ((g : A) * x)
  rw [ofFiniteIdele, diagonalCriterion, e]

theorem mem_conjByFiniteIdele_iff (Λ : Submodule ℤ D) (g : Aˣ) (z : D) :
    z ∈ conjByFiniteIdele Λ g ↔ z ⊗ₜ[ℚ] (1 : Aℚ) ∈ (finiteAdeleBox Λ).map
      ((AddMonoidHom.mulRight (↑(g⁻¹) : A)).comp (AddMonoidHom.mulLeft (g : A))) :=
  diagonalCriterion Λ g g⁻¹ z

theorem mem_finiteIdeleStabilizer_iff (Λ : Submodule ℤ D) (u : Aˣ) :
    u ∈ finiteIdeleStabilizer Λ ↔ u • (finiteAdeleBox Λ : Set A) = (finiteAdeleBox Λ : Set A) :=
  Iff.rfl

end Submodule
