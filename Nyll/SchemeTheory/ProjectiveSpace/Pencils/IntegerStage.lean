/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.FiniteFieldStage

/-!
# Replacing an integer model by a finite field model

A finitely generated integer subalgebra of the algebraic closure is contained
in a finite subextension. Only the factorization of the coefficient map is
needed for base change, avoiding any choice of field structure on the ring
of definition.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SmoothPencil

variable {K : Type u} [Field K]

/-- The map to the spectrum of a finitely generated ring of definition
factors through the spectrum of a finite field. -/
theorem exists_finite_factorization (k : Type u) [Field k] [Finite k] [Algebra k K]
    [IsAlgClosure k K] (T : Subalgebra ℤ K) (hT : T.FG) :
    ∃ (l : Type u) (_ : Field l) (_ : Algebra l K), Finite l ∧ IsAlgClosure l K ∧
      ∃ a : Spec (.of l) ⟶ Spec (.of T),
        Spec.map (CommRingCat.ofHom (algebraMap l K)) ≫ a =
          Spec.map (CommRingCat.ofHom (algebraMap T K)) := by
  obtain ⟨s, hs, he⟩ := Subalgebra.fg_def.mp hT
  let A := Algebra.adjoin k s
  have hA : A.FG := Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩
  have hle : T ≤ A.restrictScalars ℤ := by
    rw [← he]
    exact Algebra.adjoin_le_iff.mpr (Algebra.subset_adjoin (R := k) (s := s))
  have : Algebra.IsAlgebraic k A := Algebra.IsAlgebraic.of_injective A.val Subtype.val_injective
  let : Field A := inferInstanceAs (Field (Algebra.IsAlgebraic.toIntermediateField A))
  have : IsAlgClosure A K :=
    ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) A⟩
  let a : T →+* A := (Subalgebra.inclusion hle).toRingHom
  refine ⟨A, inferInstance, inferInstance, finite_stage_algebra A hA, inferInstance,
    Spec.map (CommRingCat.ofHom a), ?_⟩
  rw [← Spec.map_comp]
  rfl

end AlgebraicGeometry.SmoothPencil
