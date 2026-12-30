/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.FieldStage
public import Mathlib.FieldTheory.IntermediateField.Algebraic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite fields of definition for morphisms

The algebraic closure assumption makes every finitely generated coefficient
algebra a finite field. The two structure morphisms and their compatibility
are kept so that this construction can be iterated.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.SmoothPencil

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [Finite k] [IsAlgClosure k K]

/-- A finitely generated coefficient algebra inside the algebraic closure
of a finite field is finite. -/
theorem finite_stage_algebra (A : Subalgebra k K) (h : A.FG) : Finite A := by
  have : Algebra.FiniteType k A := A.fg_iff_finiteType.mp h
  have : Algebra.IsAlgebraic k A := Algebra.IsAlgebraic.of_injective A.val Subtype.val_injective
  have : Algebra.IsIntegral k A := Algebra.IsAlgebraic.isIntegral
  have : Module.Finite k A := Algebra.IsIntegral.finite
  exact Module.finite_of_finite k

/-- Finite field version of the relative finite presentation limit theorem. -/
theorem exists_finite_field_stage {S T X : Scheme.{u}}
    (f : S ⟶ Spec (.of k)) (d : T ⟶ S) (p : T ⟶ Spec (.of K))
    (sq : IsPullback d p f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    [CompactSpace S] [QuasiSeparatedSpace S]
    (g : X ⟶ T) [LocallyOfFinitePresentation g] [QuasiCompact g] [QuasiSeparated g] :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra k l) (_ : Algebra l K),
      Finite l ∧ IsAlgClosure l K ∧ ∃ (T₀ X₀ : Scheme.{u})
        (a : T₀ ⟶ S) (b : T₀ ⟶ Spec (.of l)) (e : T ⟶ T₀)
        (g₀ : X₀ ⟶ T₀) (r : X ⟶ X₀),
      IsPullback a b f (Spec.map (CommRingCat.ofHom (algebraMap k l))) ∧
      e ≫ a = d ∧ IsPullback e p b (Spec.map (CommRingCat.ofHom (algebraMap l K))) ∧
      FinitePresentation g₀ ∧ IsPullback r g g₀ e := by
  obtain ⟨A, hA, h⟩ := exists_field_stage f d p sq g
  have : Algebra.IsAlgebraic k A := Algebra.IsAlgebraic.of_injective A.val Subtype.val_injective
  let : Field A := inferInstanceAs (Field (Algebra.IsAlgebraic.toIntermediateField A))
  have : IsAlgClosure A K :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) A⟩
  exact ⟨A, inferInstance, inferInstance, inferInstance, finite_stage_algebra A hA,
    inferInstance, h⟩

end AlgebraicGeometry.SmoothPencil
