/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Divisors.Principal.HasPrincipalDivisorsTranscendental

import StacksCore.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Principal divisors by adjoining integral generators over a rational coordinate
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.HasPrincipalDivisors_adjoin_of_transcendental

noncomputable section
open IntermediateField

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace W2

variable (K : Type*) [Field K] [CharZero K] {LF : Type*} [Field LF] [Algebra K LF]

theorem hasPrincipalDivisors_adjoin (x : LF) (hx : Transcendental K x) (T : Finset LF)
    (hT : ∀ t ∈ T, IsIntegral (IntermediateField.adjoin K ({x} : Set LF)) t) :
    HasPrincipalDivisors K (IntermediateField.adjoin K (insert x (T : Set LF))) := by
  let A := IntermediateField.adjoin K ({x} : Set LF)
  let E := IntermediateField.adjoin A (T : Set LF)
  -- The degree formula for simple extensions gives positive rank for every
  -- generator. The finite compositum then has finite dimension over A.
  have : FiniteDimensional A E := by
    change FiniteDimensional A (IntermediateField.adjoin A (T : Set LF))
    rw [← biSup_adjoin_simple]
    refine finiteDimensional_iSup_of_finset' (s := T)
      (t := fun z => IntermediateField.adjoin A ({z} : Set LF)) ?_
    intro z hz
    apply Module.finite_of_finrank_pos
    rw [IntermediateField.finrank_adjoin]
    exact minpoly.natDegree_pos (hT z hz)
  let F := E.restrictScalars K
  have fields : F = IntermediateField.adjoin K (insert x (T : Set LF)) := by
    change (IntermediateField.adjoin (IntermediateField.adjoin K ({x} : Set LF))
      (T : Set LF)).restrictScalars K = _
    rw [adjoin_adjoin_left, Set.insert_eq]
  rw [← fields]
  let y : F := ⟨x, E.algebraMap_mem (⟨x, mem_adjoin_simple_self K x⟩ : A)⟩
  have hy : Transcendental K y :=
    (transcendental_algebraMap_iff (R := K) (S := F) (A := LF) Subtype.val_injective).mp hx
  -- Restricting scalars leaves the ambient field unchanged. Identify the two
  -- rational coordinate fields by lifting the inner one to the ambient field.
  let B := IntermediateField.adjoin K ({y} : Set F)
  have liftEq : lift B = A := lift_adjoin_simple K F y
  let i : B ≃+* A := ((liftAlgEquiv B).trans (equivOfEq liftEq)).toRingEquiv
  let j : F ≃+* E := RingEquiv.refl E
  have square : (algebraMap A E).comp i.toRingHom = j.toRingHom.comp (algebraMap B F) := by
    apply RingHom.ext
    intro b
    rfl
  have : FiniteDimensional B F := by
    apply Module.finite_of_finrank_pos
    rw [Algebra.finrank_eq_of_equiv_equiv i j square]
    have free : Module.Free A E := Module.Free.of_divisionRing _ _
    have torsion : Module.IsTorsionFree A E := Module.Flat.isTorsionFree
    exact Module.finrank_pos
  exact hasPrincipalDivisors_of_transcendental K y hy

end W2
end AlgebraicCurve

open _root_.AlgebraicCurve

theorem _root_.AlgebraicCurve.hasPrincipalDivisors_adjoin_of_transcendental (K : Type*) [Field K]
  [CharZero K] {LF : Type*} [Field LF] [Algebra K LF]
    (x : LF) (hx : Transcendental K x) (T : Finset LF)
    (hT : ∀ t ∈ T, IsIntegral (IntermediateField.adjoin K ({x} : Set LF)) t) :
    HasPrincipalDivisors K (IntermediateField.adjoin K (insert x (T : Set LF))) :=
  AlgebraicCurve.W2.hasPrincipalDivisors_adjoin K x hx T hT

end
end AlgebraicCurves.Divisors.Proofs.HasPrincipalDivisors_adjoin_of_transcendental
end ProofImplementation
