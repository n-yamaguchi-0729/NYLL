/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.FieldTheory.IntermediateField.Basic

/-!
# Is Integral adjoin intermediate Field mk
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs.IsIntegral_adjoin_intermediateField_mk

theorem _root_.AlgebraicCurve.isIntegral_adjoin_intermediateField_mk {L F : Type*} [Field L] [Field
  F] [Algebra L F] (E : IntermediateField L F) {j x : F} (hj : j ∈ E) (hx : x ∈ E) (h : IsIntegral
  (Algebra.adjoin L {j}) x) : IsIntegral (Algebra.adjoin L {(⟨j, hj⟩ : E)}) (⟨x, hx⟩ : E) := by
  let B := Algebra.adjoin L ({(⟨j, hj⟩ : E)} : Set E)
  let C := Algebra.adjoin L ({j} : Set F)
  have hmap : B.map E.val = C := by
    rw [← Algebra.adjoin_image, Set.image_singleton]
    rfl
  let e := Subalgebra.equivOfEq _ _ hmap
  let f := e.toAlgHom.comp (E.val.subalgebraMap B)
  have hf : Function.Surjective f := e.surjective.comp (E.val.subalgebraMap_surjective B)
  have hf' : Function.Injective f :=
    e.injective.comp (fun a b hab =>
      Subtype.ext (E.val.injective (congrArg (fun x : B.map E.val => (x : F)) hab)))
  obtain ⟨p, hp, hpx⟩ := h
  obtain ⟨q, hq⟩ := Polynomial.map_surjective (f := f.toRingHom) hf p
  refine ⟨q, hf'.monic_map_iff.mpr (hq.symm ▸ hp), ?_⟩
  apply (E.val).injective
  rw [map_zero, Polynomial.hom_eval₂]
  rw [← hq, Polynomial.eval₂_map] at hpx
  exact hpx
end AlgebraicCurves.FunctionFields.Proofs.IsIntegral_adjoin_intermediateField_mk
end ProofImplementation
