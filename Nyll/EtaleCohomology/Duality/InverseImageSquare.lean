/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.CoverTriangleModules

/-!
# Inverse image on an invariant subscheme

Both comparisons used in the naturality of the boundary pairing follow
from composition of inverse images. No Cartesian property of the square
is required.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology

namespace EtaleCohomology.Duality

variable (Λ : Type) [CommRing Λ] {X Y : Scheme.{u}}
    (i : Y ⟶ X) (f : X ⟶ X) (g : Y ⟶ Y) (w : g ≫ i = i ≫ f)

include w

/-- Comparison for the two composites of inverse images. -/
def inverseImageSquare :
    etaleModuleInverseImage.{u, 0} Λ i ⋙ etaleModuleInverseImage.{u, 0} Λ g ≅
      etaleModuleInverseImage.{u, 0} Λ f ⋙ etaleModuleInverseImage.{u, 0} Λ i :=
  (etaleModuleInverseImageCompIso.{u, 0} Λ g i).symm ≪≫
    eqToIso (congrArg (fun a => etaleModuleInverseImage.{u, 0} Λ a) w) ≪≫
    etaleModuleInverseImageCompIso.{u, 0} Λ i f

/-- Comparison for the right adjoint to extension by zero. -/
def restrictionSquare [IsOpenImmersion i] :
    etaleModuleRestriction.{u, 0} Λ i ⋙ etaleModuleInverseImage.{u, 0} Λ g ≅
      etaleModuleInverseImage.{u, 0} Λ f ⋙ etaleModuleRestriction.{u, 0} Λ i :=
  Functor.isoWhiskerRight (etaleModuleInverseImageRestrictionIso.{u, 0} Λ i).symm _ ≪≫
    inverseImageSquare Λ i f g w ≪≫
    Functor.isoWhiskerLeft _ (etaleModuleInverseImageRestrictionIso.{u, 0} Λ i)

end EtaleCohomology.Duality
