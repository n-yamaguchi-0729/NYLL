/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Coordinates on the parameter line of a pencil

Identify the affine space used by the incidence construction with the
spectrum of the univariate polynomial ring, over the coefficient field.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SmoothPencil

variable (k : Type u) [Field k]

/-- Polynomial coordinates compatible with the ground field. -/
theorem exists_polynomial_coordinates :
    ∃ t : 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ≅ Spec (.of (Polynomial k)),
      t.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) =
        (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) := by
  let I := ULift.{u} (Fin 1)
  let a := AffineSpace.SpecIso I (.of k)
  let e := MvPolynomial.uniqueAlgEquiv k I
  let b : Spec (.of (MvPolynomial I k)) ≅ Spec (.of (Polynomial k)) :=
    Scheme.Spec.mapIso e.symm.toRingEquiv.toCommRingCatIso.op
  refine ⟨a ≪≫ b, ?_⟩
  rw [Iso.trans_hom, Category.assoc, ← Iso.eq_inv_comp]
  change Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ _ =
    (AffineSpace.SpecIso I (.of k)).inv ≫ _
  rw [AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
  congr 1
  ext r : 2
  exact e.symm.commutes r

end AlgebraicGeometry.SmoothPencil
