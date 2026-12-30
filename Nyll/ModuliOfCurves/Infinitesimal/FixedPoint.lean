/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.Derivation
public import StacksFrontier.AlgebraicGeometry.Curves.SheafDerivationNodalDescent

/-!
# Fixed points of infinitesimal displacements

If the displacement is constant at a point, evaluation of its coefficient
there vanishes on every function. Thus the sheaf derivation preserves
the ideal of the point.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField

open CategoryTheory AlgebraicGeometry TrivSqZeroExt Stacks.Curves

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (v : AffineVectorField p) {U : X.Opens} {R : CommRingCat.{u}}

theorem coefficient_at_fixed (hU : IsAffineOpen U) (q : Spec R ⟶ X)
    (hq : ∀ x, q x ∈ U) (he : v.point q = dualNumberToBase R ≫ q) (s : Γ(X, U)) :
    (coordinates q hq).hom (v.coefficient hU s) = 0 := by
  let t := coordinates q hq
  have ht : Spec.map t ≫ hU.fromSpec = q := coordinates_factor hU q hq
  have e : v.chartMap hU ≫ dualMap t =
      t ≫ CommRingCat.ofHom (algebraMap R (DualNumber R)) := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, v.chartMap_factor,
      v.natural, ht, he]
    rfl
  exact congrArg (fun a : Γ(X, U) ⟶ dual R => snd (a.hom s)) e

/-- A fixed rational point gives a zero of the associated vector field. -/
theorem fixes (q : Spec (.of k) ⟶ X) (x : Spec (.of k))
    (hx : IsClosed ({q x} : Set X)) (he : v.point q = dualNumberToBase k ≫ q) :
    v.derivation.Fixes (q x) hx := by
  rw [SheafDerivationOf.fixes_iff_basicOpen]
  intro V s _ hs
  have hV : IsAffineOpen V.val := V.property
  rw [v.derivation_affine hV] at hs
  have hq : ∀ y, q y ∈ V.val := fun y => by
    rw [Subsingleton.elim y x]
    exact X.basicOpen_le _ hs
  let t := coordinates q hq
  have hmem : Spec.map t x ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen (v.coefficient hV s) := by
    change (Spec.map t ≫ hV.fromSpec) x ∈ X.basicOpen (v.coefficient hV s)
    rw [show Spec.map t ≫ hV.fromSpec = q from coordinates_factor hV q hq]
    exact hs
  rw [hV.fromSpec_preimage_basicOpen] at hmem
  apply (PrimeSpectrum.mem_basicOpen _ _).mp hmem
  change t.hom (v.coefficient hV s) ∈ (x : PrimeSpectrum k).asIdeal
  rw [show t.hom (v.coefficient hV s) = 0 from
    v.coefficient_at_fixed hV q hq he s]
  exact Ideal.zero_mem _

end Nyll.ModuliOfCurves.Infinitesimal.AffineVectorField
