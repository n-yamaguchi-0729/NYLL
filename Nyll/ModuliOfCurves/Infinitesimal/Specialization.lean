/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Infinitesimal.DualMap

/-!
# Specializing a universal infinitesimal point

An arbitrary map `k[ε] → R` extends along the coefficientwise map
`k[ε] → R[ε]` by substituting its value on `ε`. The resulting triangle
is used to test equality of maps of the entire first-order family.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory AlgebraicGeometry
open scoped DualNumber

universe u

variable {K R : CommRingCat.{u}} (b : dual K ⟶ R)

/-- Substitute `b(ε)` for `ε` in `R[ε]`. -/
def specialize : dual R ⟶ R :=
  CommRingCat.ofHom (DualNumber.lift (R := R) (A := R) (B := R)
    ⟨(AlgHom.id R R, b.hom ε),
      by change b.hom ε * b.hom ε = 0
         rw [← map_mul, DualNumber.eps_mul_eps, map_zero],
      fun _ => Commute.all _ _⟩).toRingHom

theorem specialize_apply (z : DualNumber R) :
    (specialize b).hom z = z.fst + z.snd * b.hom ε := rfl

/-- The specialization is a retraction of the inclusion of constants. -/
@[reassoc (attr := simp)]
theorem specialize_toBase :
    Spec.map (specialize b) ≫ dualNumberToBase R = 𝟙 _ := by
  rw [dualNumberToBase, ← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change r + 0 * b.hom ε = r
  rw [zero_mul, add_zero]

/-- The coefficientwise map followed by specialization is the given point. -/
theorem dualMap_specialize (f : K ⟶ R)
    (hf : CommRingCat.ofHom (algebraMap K (DualNumber K)) ≫ b = f) :
    dualMap f ≫ specialize b = b := by
  subst f
  let e := CommRingCat.ofHom (algebraMap K (DualNumber K)) ≫ b
  apply CommRingCat.hom_ext
  apply DualNumber.ringHom_ext
  · apply RingHom.ext
    intro x
    change e.hom x + e.hom 0 * b.hom ε = e.hom x
    rw [map_zero, zero_mul, add_zero]
  · change e.hom 0 + e.hom 1 * b.hom ε = b.hom ε
    rw [map_zero, map_one, one_mul, zero_add]

end Nyll.ModuliOfCurves.Infinitesimal
