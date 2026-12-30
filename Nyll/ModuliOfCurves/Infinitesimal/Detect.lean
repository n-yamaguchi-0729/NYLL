/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Action
public import Nyll.ModuliOfCurves.Infinitesimal.AffineTests
public import Nyll.ModuliOfCurves.Infinitesimal.Vanishing

/-!
# Detecting the identity on the first-order family

An endomorphism reducing to the identity is the identity if its
derivation vanishes. The argument uses the specialization of the lifted
point for arbitrary affine tests of the total space.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal.Vertical

open CategoryTheory AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X Z : Scheme.{u}}
  {π : Z ⟶ X} {b : Z ⟶ Spec (dual (.of k))} {p : X ⟶ Spec (.of k)}

/-- No smoothness, properness or reducedness hypothesis is required. -/
theorem eq_id_of_zero (σ : Vertical b) (sq : IsPullback π b p (dualNumberToBase k))
    (hz : (σ.field sq).derivation = 0) : σ.hom = 𝟙 Z := by
  apply sq.hom_ext
  · rw [Category.id_comp]
    apply eq_of_affine_tests π
    intro R j U hj
    have h := σ.specialize_field sq j
    rw [(σ.field sq).point_of_zero hz U.property _ hj, specialize_toBase_assoc] at h
    exact h.symm
  · rw [Category.id_comp, σ.over]

end Nyll.ModuliOfCurves.Infinitesimal.Vertical
