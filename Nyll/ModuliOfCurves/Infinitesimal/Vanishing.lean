/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Derivation

/-!
# Detecting infinitesimal displacements

Vanishing of the sheaf derivation implies constancy on affine tests
landing in an affine open. In particular the construction has no kernel
on such tests.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField

open CategoryTheory AlgebraicGeometry TrivSqZeroExt Stacks.Curves

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (v : AffineVectorField p) {U : X.Opens} {R : CommRingCat.{u}}

theorem chartMap_of_zero (hz : v.derivation = 0) (hU : IsAffineOpen U) :
    v.chartMap hU = CommRingCat.ofHom (algebraMap Γ(X, U) (DualNumber Γ(X, U))) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  refine TrivSqZeroExt.ext (v.chartMap_fst hU s) ?_
  change v.coefficient hU s = 0
  rw [← v.derivation_affine hU, hz]
  rfl

theorem point_fromSpec_of_zero (hz : v.derivation = 0) (hU : IsAffineOpen U) :
    v.point hU.fromSpec = dualNumberToBase Γ(X, U) ≫ hU.fromSpec := by
  rw [← v.chartMap_factor hU, v.chartMap_of_zero hz hU]
  rfl

/-- A displacement with zero derivation is constant on all points in any
affine patch, with no reduction assumption on the test ring. -/
theorem point_of_zero (hz : v.derivation = 0) (hU : IsAffineOpen U)
    (q : Spec R ⟶ X) (hq : ∀ x, q x ∈ U) : v.point q = dualNumberToBase R ≫ q := by
  have h := v.natural (coordinates q hq) hU.fromSpec
  rw [coordinates_factor hU, v.point_fromSpec_of_zero hz hU, dualMap_toBase_assoc,
    coordinates_factor hU] at h
  exact h.symm

end Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField
