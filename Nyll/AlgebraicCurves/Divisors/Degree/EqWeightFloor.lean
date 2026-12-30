module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Exists divisor forall eq weight Floor
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs.Exists_divisor_forall_eq_weightFloor

open AlgebraicCurve

namespace DivexG

theorem exists_divisor_ord (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] [IsCurveOver K
  F] (f : F) :
    ∃ D : Divisor K F, ∀ v : Place K F, D v = v.ord f := by
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨D, coeff, _⟩ := HasPrincipalDivisors.existsUnique_orderDivisor (K := K) f
  exact ⟨D, coeff⟩

end DivexG

theorem _root_.AlgebraicCurve.exists_divisor_forall_eq_weightFloor
    (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F]
    (y : F) (m : ℕ) :
    ∃ D : AlgebraicCurve.Divisor K F, ∀ w : AlgebraicCurve.Place K F,
      D w = (if 0 < w.ord y then (2 * (m : ℤ) * w.ord y) / 3 else 0)
          + (if 0 < w.ord (y - 1728) then ((m : ℤ) * w.ord (y - 1728)) / 2 else 0)
          + (if w.ord y < 0 then (m : ℤ) * w.ord y else 0) := by
  obtain ⟨A, hA⟩ := DivexG.exists_divisor_ord K y
  obtain ⟨B, hB⟩ := DivexG.exists_divisor_ord K (y - 1728)
  let atZero (z : ℤ) := if 0 < z then 2 * (m : ℤ) * z / 3 else 0
  let atElliptic (z : ℤ) := if 0 < z then (m : ℤ) * z / 2 else 0
  let atPole (z : ℤ) := if z < 0 then (m : ℤ) * z else 0
  refine ⟨Finsupp.mapRange atZero (by simp only [lt_self_iff_false, ↓reduceIte, atZero]) A +
    Finsupp.mapRange atElliptic (by simp only [lt_self_iff_false, ↓reduceIte, atElliptic]) B +
    Finsupp.mapRange atPole (by simp only [lt_self_iff_false, ↓reduceIte, atPole]) A, ?_⟩
  intro w
  simp only [add_apply, Finsupp.mapRange_apply, hA, hB, atZero, atElliptic, atPole]

end AlgebraicCurves.Divisors.Proofs.Exists_divisor_forall_eq_weightFloor
end ProofImplementation
