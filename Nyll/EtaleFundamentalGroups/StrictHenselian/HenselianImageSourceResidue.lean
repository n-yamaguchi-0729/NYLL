/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.HenselianNoetherianImageResidue

public import StacksFrontier.RingTheory.Henselian.StrictHenselization.Quotient

/-!
# Residue comparison before passing to henselization images

The actual image stage is a local quotient of its actual ordinary
henselization. The quotient induces an isomorphism on the native residue
fields, preserving both the map to the original ring and the transitions.

This permits a finite étale cover already descended over an image-stage
closed fibre to be regarded over the closed fibre of the original
henselization. It supplies no Artin approximation or smooth factorization.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.HenselianNoetherianImageStages

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [HenselianLocalRing A]

instance imageProjection_isLocalHom (i : FGSubalgebra R A) :
    IsLocalHom (imageProjection R A i) :=
  IsLocalHom.of_surjective (imageProjection R A i)
    (henselianStageMap R A i).rangeRestrict_surjective

/-- The residue field before taking the actual image and the residue
field of the actual image are canonically identified. -/
def sourceImageResidueEquiv (i : FGSubalgebra R A) :
    IsLocalRing.ResidueField (henselianStage R A i) ≃+*
      IsLocalRing.ResidueField (image R A i) :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.map (imageProjection R A i))
    (Stacks.StrictHenselization.QuotientDescent.residueField_map_bijective_of_surjective
      (imageProjection R A i) (henselianStageMap R A i).rangeRestrict_surjective)

/-- The actual source transitions descend to the existing image
inclusions, without requiring either henselian lift to be injective. -/
theorem imageProjection_comp_transition {i j : FGSubalgebra R A} (h : i ≤ j) :
    (imageProjection R A j).comp (henselianTransition R A h) =
      (Subalgebra.inclusion (image_mono R A h)).toRingHom.comp
        (imageProjection R A i) := by
  apply RingHom.ext
  intro a
  apply Subtype.ext
  exact RingHom.congr_fun (henselianStageMap_comp_transition R A h) a

/-- The residue identifications retain the original transition maps. -/
theorem sourceImageResidueEquiv_transition {i j : FGSubalgebra R A} (h : i ≤ j) :
    let _ : IsLocalHom (Subalgebra.inclusion (image_mono R A h)).toRingHom :=
      image_inclusion_isLocalHom R A h
    (sourceImageResidueEquiv R A j).toRingHom.comp
        (IsLocalRing.ResidueField.map (henselianTransition R A h)) =
      (IsLocalRing.ResidueField.map
        (Subalgebra.inclusion (image_mono R A h)).toRingHom).comp
          (sourceImageResidueEquiv R A i).toRingHom := by
  intro inclusionLocal
  change (IsLocalRing.ResidueField.map (imageProjection R A j)).comp
      (IsLocalRing.ResidueField.map (henselianTransition R A h)) =
    (IsLocalRing.ResidueField.map
      (Subalgebra.inclusion (image_mono R A h)).toRingHom).comp
      (IsLocalRing.ResidueField.map (imageProjection R A i))
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective
    (R := henselianStage R A i) x
  simp only [RingHom.comp_apply, IsLocalRing.ResidueField.map_residue]
  exact congrArg (IsLocalRing.residue (image R A j))
    (RingHom.congr_fun (imageProjection_comp_transition R A h) a)

end AlgebraicGeometry.HenselianNoetherianImageStages
