/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Embedding
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Proper finite separable extensions of Galois extensions

Fried–Jarden, Theorem 15.3.1(b). No common ambient field is required in
the statement. The separable closure of the top field supplies one.
-/

@[expose] public section

noncomputable section

namespace HilbertianFields

open IntermediateField

variable {K : Type*} [Field K]

/-- Every proper finite separable extension of a Galois extension of a
Hilbertian field is Hilbertian. The Galois extension may be infinite. -/
theorem IsHilbertian.weissauer_galois (hK : IsHilbertian K)
    (N : Type*) [Field N] [Algebra K N] [IsGalois K N]
    {L : Type*} [Field L] [Algebra N L] [FiniteDimensional N L] [Algebra.IsSeparable N L]
    (hproper : ¬ Function.Surjective (algebraMap N L)) : IsHilbertian L := by
  let Ω := SeparableClosure L
  let : Algebra N Ω := ((algebraMap L Ω).comp (algebraMap N L)).toAlgebra
  have : IsScalarTower N L Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsSepClosure N Ω := ⟨inferInstance, Algebra.IsSeparable.trans N L Ω⟩
  let : Algebra K Ω := ((algebraMap N Ω).comp (algebraMap K N)).toAlgebra
  have : IsScalarTower K N Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsSepClosure K Ω := ⟨inferInstance, Algebra.IsSeparable.trans K N Ω⟩
  let i := IsScalarTower.toAlgHom K N Ω
  let f := IsScalarTower.toAlgHom N L Ω
  have : IsGalois K i.fieldRange := IsGalois.of_algEquiv i.equivFieldRange
  apply hK.weissauer_of_embedding i.fieldRange le_rfl f
  intro h
  apply hproper
  intro z
  obtain ⟨y, hy⟩ := h (show f z ∈ f.fieldRange.restrictScalars K from ⟨z, rfl⟩)
  exact ⟨y, f.injective hy⟩

end HilbertianFields
