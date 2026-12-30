/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
import StacksFrontier.RingTheory.Jacobson.FiniteTypeIntMaximal

/-!
# Finite characteristic specialization after an integral extension

The integral closure of a finite type integer algebra need not have
finite residue fields. Nevertheless a maximal ideal has residue field
algebraic over a finite field. This supplies a geometric point with
values in the algebraic closure of a finite field.
-/

public section

universe u

namespace AlgebraicGeometry

/-- A nonzero integral extension of a finite type integer algebra has
a point in the algebraic closure of a finite field. -/
theorem exists_map_to_algebraicClosure_finite
    (R S : Type u) [CommRing R] [CommRing S] [Nontrivial S]
    [Algebra.FiniteType ℤ R] [Algebra R S] [Algebra.IsIntegral R S] :
    ∃ (κ : Type u) (_ : Field κ) (_ : Finite κ), Nonempty (S →+* AlgebraicClosure κ) := by
  obtain ⟨I, hI⟩ := Ideal.exists_maximal S
  let m := I.under R
  have hm : m.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal I
  let := Ideal.Quotient.field I
  let := Ideal.Quotient.field m
  have : I.LiesOver m := inferInstanceAs (I.LiesOver (I.under R))
  let t : (S ⧸ I) →ₐ[R ⧸ m] AlgebraicClosure (R ⧸ m) := IsAlgClosed.lift
  exact ⟨R ⧸ m, _, finite_quotient_of_isMaximal_of_finiteType_int m,
    ⟨t.toRingHom.comp (Ideal.Quotient.mk I)⟩⟩

end AlgebraicGeometry
