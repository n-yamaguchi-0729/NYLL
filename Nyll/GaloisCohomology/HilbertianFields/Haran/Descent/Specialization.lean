/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Specialization at a transcendental element

Generic separability is preserved under substitution of a
transcendental element. The specialized equations in two different
fields containing the parameter define the same equation over an
ambient field.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial IntermediateField

variable {K E : Type*} [Field K] [Field E] [Algebra K E] {x : E} {p : K[X][X]}

/-- Substitution of a transcendental element preserves generic
separability, by extension of the parameter map to the fraction field. -/
theorem separable_map_aeval_of_transcendental (hx : Transcendental K x)
    (hsep : (p.map (algebraMap K[X] (FractionRing K[X]))).Separable) :
    (p.map (aeval x : K[X] →ₐ[K] E).toRingHom).Separable := by
  let f := (aeval x : K[X] →ₐ[K] E).toRingHom
  have hf : Function.Injective f := transcendental_iff_injective.mp hx
  let j := IsFractionRing.lift (K := FractionRing K[X]) hf
  have he : j.comp (algebraMap K[X] (FractionRing K[X])) = f :=
    RingHom.ext fun a ↦ IsFractionRing.lift_algebraMap (K := FractionRing K[X]) hf a
  have h := hsep.map (f := j)
  rw [Polynomial.map_map, he] at h
  exact h

/-- Specialize in any intermediate field containing the parameter and
then map the coefficients into the ambient field. -/
theorem map_aeval_intermediateField {L : Type*} [Field L] [Algebra K L]
    [Algebra L E] [IsScalarTower K L E] {B : IntermediateField L E}
    (hx : x ∈ B) (p : K[X][X]) :
    (p.map (aeval (⟨x, hx⟩ : B) : K[X] →ₐ[K] B).toRingHom).map (algebraMap B E) =
      p.map (aeval x : K[X] →ₐ[K] E).toRingHom := by
  have : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq' rfl
  rw [Polynomial.map_map]
  refine congrArg (fun f ↦ p.map f) (RingHom.ext fun q ↦ ?_)
  exact (aeval_algebraMap_apply E (⟨x, hx⟩ : B) q).symm

end HilbertianFields.Haran
