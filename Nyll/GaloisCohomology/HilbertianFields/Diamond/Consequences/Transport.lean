/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension

/-!
# Transporting Hilbertianity through a field isomorphism

This lets us work with intermediate fields of a fixed separable closure
and return to the original extension at the end.
-/

@[expose] public section

namespace HilbertianFields

variable {K L : Type*} [Field K] [Field L]

/-- Hilbertianity is preserved by a field isomorphism, viewed as a
separable extension of degree one. -/
theorem IsHilbertian.ringEquiv (hK : IsHilbertian K) (e : K ≃+* L) : IsHilbertian L := by
  let : Algebra K L := e.toRingHom.toAlgebra
  have hs : Function.Surjective (algebraMap K L) := e.surjective
  have : FiniteDimensional K L := FiniteDimensional.of_surjective (Algebra.linearMap K L) hs
  have : Algebra.IsSeparable K L := by
    constructor
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact isSeparable_algebraMap x
  exact hK.finite_extension L

end HilbertianFields
