/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.FinitePresentation

import StacksFrontier.AlgebraicGeometry.Morphisms.PseudoCoherentFrom

/-!
# A finite-presentation ambient scheme for an affine finite-type scheme

Stacks supplies a closed immersion into finite-dimensional affine space.
Its projection is smooth and therefore locally of finite presentation.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- An actual affine finite-type scheme over an arbitrary ring embeds as
a closed subscheme of an affine scheme of finite presentation over that ring. -/
theorem exists_affine_finitePresentation_ambient
    {R : Type u} [CommRing R] {X : Scheme.{u}} [IsAffine X]
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] :
    ∃ (Y : Scheme.{u}) (i : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of R)),
      IsAffine Y ∧ IsClosedImmersion i ∧ LocallyOfFinitePresentation g ∧ i ≫ g = f := by
  obtain ⟨n, i, hi, w⟩ := exists_isClosedImmersion_affineSpace f
  exact ⟨_, i, (AffineSpace.over (ULift.{u} (Fin n)) (Spec (.of R))).hom,
    inferInstance, hi,
    inferInstanceAs (LocallyOfFinitePresentation
      (𝔸(ULift.{u} (Fin n); Spec (.of R)) ↘ Spec (.of R))), w⟩

end AlgebraicGeometry
