/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.HenselianNoetherianCompletionImages
public import Nyll.SchemeTheory.RingTheory.Henselian.FilteredColimit
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Nyll.SchemeTheory.RingTheory.LocalRing.FilteredColimit
import StacksFrontier.RingTheory.Henselian.Criteria

/-!
# Local, henselian and residue properties of the completion colimit

The actual colimit of completed image rings is henselian, and the
original ring maps to it faithfully flatly by a local homomorphism.
Its existing residue map is local and surjective. The native residue
lift is therefore a field isomorphism, with the original quotient map
as its literal composite and the native base residue map as its inverse.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.HenselianNoetherianImageStages

variable (R A : Type u) [CommRing R] [IsNoetherianRing R]
  [CommRing A] [Algebra R A] [HenselianLocalRing A]

attribute [local instance] image_isNoetherianRing

/-- Every actual complete image stage is henselian at its native maximal ideal. -/
instance completionStage_henselianLocalRing (i : FGSubalgebra R A) :
    HenselianLocalRing (completionStage R A i) :=
  henselianLocalRing_of_isAdicComplete_maximalIdeal (completionStage R A i)

/-- Henselianity is supplied by the actual filtered diagram of completions. -/
instance completionColimit_henselianLocalRing :
    HenselianLocalRing (completionColimit R A) :=
  CommRingCat.henselianLocalRing_of_isColimit (completionDiagram R A)
    (completionCocone R A) (completionCoconeIsColimit R A)
    (fun {_ _} f => completionTransition_isLocalHom R A f.le)

/-- The actual map from the original henselian ring to the completion colimit is local. -/
instance completionBaseMap_isLocalHom : IsLocalHom (completionBaseMap R A).hom := by
  constructor
  intro a ha
  have e : completionResidueMap R A (completionBaseMap R A a) = IsLocalRing.residue A a :=
    ConcreteCategory.congr_hom (completionBaseMap_residue R A) a
  exact isUnit_of_map_unit (IsLocalRing.residue A) a (e ▸ ha.map (completionResidueMap R A).hom)

/-- Flatness and localness make the constructed base map faithfully flat. -/
theorem completionBaseMap_faithfullyFlat : (completionBaseMap R A).hom.FaithfullyFlat := by
  let _completionAlgebra : Algebra A (completionColimit R A) :=
    (completionBaseMap R A).hom.toAlgebra
  have : Module.Flat A (completionColimit R A) := completionBaseMap_flat R A
  have : IsLocalHom (algebraMap A (completionColimit R A)) := by
    change IsLocalHom (completionBaseMap R A).hom
    exact completionBaseMap_isLocalHom R A
  change Module.FaithfullyFlat A (completionColimit R A)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

omit [IsNoetherianRing R] in
private theorem residue_apply (a : A) :
    completionResidueMap R A (completionBaseMap R A a) = IsLocalRing.residue A a := by
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (completionBaseMap_residue R A)) a

omit [IsNoetherianRing R] in
/-- The original residue quotient makes the specified colimit residue map surjective. -/
theorem completionResidueMap_surjective : Function.Surjective (completionResidueMap R A) := by
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have e : completionResidueMap R A (completionBaseMap R A a) = IsLocalRing.residue A a :=
    residue_apply R A a
  exact ⟨completionBaseMap R A a, e⟩

instance completionResidueMap_isLocalHom : IsLocalHom (completionResidueMap R A).hom :=
  IsLocalHom.of_surjective _ (completionResidueMap_surjective R A)

/-- The actual colimit residue field is canonically the original residue field. -/
def completionResidueEquiv : IsLocalRing.ResidueField (completionColimit R A) ≃+*
    IsLocalRing.ResidueField A :=
  RingEquiv.ofBijective (IsLocalRing.ResidueField.lift (completionResidueMap R A).hom)
    ⟨RingHom.injective _, fun x => by
      obtain ⟨a, ha⟩ := completionResidueMap_surjective R A x
      exact ⟨IsLocalRing.residue (completionColimit R A) a, ha⟩⟩

/-- The residue comparison preserves the original ring's specified quotient. -/
theorem completionResidueEquiv_base_residue (a : A) :
    completionResidueEquiv R A
        (IsLocalRing.residue (completionColimit R A) (completionBaseMap R A a)) =
      IsLocalRing.residue A a := by
  change completionResidueMap R A (completionBaseMap R A a) = IsLocalRing.residue A a
  exact residue_apply R A a

/-- Its inverse is the native residue map of the original actual base map. -/
theorem completionResidueEquiv_symm_toRingHom :
    (completionResidueEquiv R A).symm.toRingHom =
      IsLocalRing.ResidueField.map (completionBaseMap R A).hom := by
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  apply (completionResidueEquiv R A).injective
  change completionResidueEquiv R A
      ((completionResidueEquiv R A).symm (IsLocalRing.residue A a)) =
    completionResidueEquiv R A
      (IsLocalRing.ResidueField.map (completionBaseMap R A).hom (IsLocalRing.residue A a))
  rw [RingEquiv.apply_symm_apply, IsLocalRing.ResidueField.map_residue]
  exact (completionResidueEquiv_base_residue R A a).symm

end AlgebraicGeometry.HenselianNoetherianImageStages
