/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Subalgebra.Tower

/-! # Transport of integral elements with a prescribed generator -/

public section

namespace AlgebraicCurve

/-- Transport a monic equation to any subalgebra containing the image of the
generator. The coefficient ring can grow independently of the ambient map. -/
theorem isIntegral_map_of_generator_mem {K F B : Type*}
    [CommRing K] [CommRing F] [CommRing B] [Algebra K F] [Algebra K B]
    (φ : F →ₐ[K] B) (S : Subalgebra K B) {j x : F}
    (hj : φ j ∈ S) (hx : IsIntegral (Algebra.adjoin K {j}) x) : IsIntegral S (φ x) := by
  let A := Algebra.adjoin K ({j} : Set F)
  have image : A ≤ S.comap φ := by
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr hj
  let coeff : A →+* S := (φ.toRingHom.comp (algebraMap A F)).codRestrict S
    (fun a => image a.property)
  have eqn : (algebraMap S B).comp coeff = φ.toRingHom.comp (algebraMap A F) := rfl
  apply RingHom.IsIntegralElem.of_comp (f := coeff) (g := algebraMap S B)
  rw [eqn]
  exact RingHom.IsIntegralElem.map (f := algebraMap A F) hx φ.toRingHom

theorem isIntegral_adjoin_map_algHom {K F F' : Type*} [CommRing K] [CommRing F]
    [CommRing F'] [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') {j x : F}
    (hx : IsIntegral (Algebra.adjoin K {j}) x) : IsIntegral (Algebra.adjoin K {φ j}) (φ x) :=
  isIntegral_map_of_generator_mem φ (Algebra.adjoin K {φ j}) (j := j)
    (Algebra.subset_adjoin (Set.mem_singleton (φ j))) hx

theorem isIntegral_adjoin_of_isScalarTower {K L F : Type*} [CommRing K] [CommRing L]
    [CommRing F] [Algebra K L] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    {j x : F} (hx : IsIntegral (Algebra.adjoin K {j}) x) : IsIntegral (Algebra.adjoin L {j}) x :=
  isIntegral_map_of_generator_mem (AlgHom.id K F) ((Algebra.adjoin L {j}).restrictScalars K)
    (j := j) (Algebra.subset_adjoin (R := L) (Set.mem_singleton j)) hx

end AlgebraicCurve
