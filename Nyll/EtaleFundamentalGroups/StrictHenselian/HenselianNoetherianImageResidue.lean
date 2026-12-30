/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.HenselianNoetherianImageStages
public import Nyll.SchemeTheory.Descent.NoetherianImageResidueLimit
public import Nyll.SchemeTheory.RingTheory.Ramification.NativeMaximalResidue
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Residue fields of the actual henselian Noetherian image stages

The image inclusions are local. Thus the contracted stage primes in
`SubalgebraStages.residueDiagram` are the actual maximal ideals. Their
canonical quotient-to-residue equivalences intertwine the existing
residue transitions and the local-ring residue maps.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open EtaleFundamentalGroups.Inertia

namespace AlgebraicGeometry.HenselianNoetherianImageStages

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [HenselianLocalRing A]

/-- The inclusion between two actual henselian image stages is local:
its composite with the target inclusion is the original local inclusion. -/
instance image_inclusion_isLocalHom {i j : FGSubalgebra R A} (h : i ≤ j) :
    IsLocalHom (Subalgebra.inclusion (image_mono R A h)).toRingHom := by
  have : IsLocalHom ((image R A j).val.toRingHom.comp
      (Subalgebra.inclusion (image_mono R A h)).toRingHom) := by
    change IsLocalHom (image R A i).val.toRingHom
    infer_instance
  exact isLocalHom_of_comp
    (Subalgebra.inclusion (image_mono R A h)).toRingHom (image R A j).val.toRingHom

/-- The actual contracted-prime residue field is canonically the native
local-ring residue quotient of the same image stage. -/
def imageResidueFieldEquiv (i : FGSubalgebra R A) :
    (SubalgebraStages.residuePrime
      (images R A) (IsLocalRing.maximalIdeal A) i).ResidueField ≃+*
        IsLocalRing.ResidueField (image R A i) := by
  let p := SubalgebraStages.residuePrime (images R A) (IsLocalRing.maximalIdeal A) i
  have hp : p = IsLocalRing.maximalIdeal (image R A i) :=
    IsLocalRing.maximalIdeal_comap (image R A i).val.toRingHom
  have : p.IsMaximal :=
    hp.symm ▸ (inferInstance : (IsLocalRing.maximalIdeal (image R A i)).IsMaximal)
  exact (maximalQuotientResidueEquiv p).symm.trans (Ideal.quotEquivOfEq hp)

/-- The stage comparison preserves the original residue projection. -/
theorem imageResidueFieldEquiv_algebraMap (i : FGSubalgebra R A)
    (a : image R A i) :
    imageResidueFieldEquiv R A i
        (algebraMap (image R A i)
          (SubalgebraStages.residuePrime
            (images R A) (IsLocalRing.maximalIdeal A) i).ResidueField a) =
      IsLocalRing.residue (image R A i) a := by
  let p := SubalgebraStages.residuePrime (images R A) (IsLocalRing.maximalIdeal A) i
  have hp : p = IsLocalRing.maximalIdeal (image R A i) :=
    IsLocalRing.maximalIdeal_comap (image R A i).val.toRingHom
  have : p.IsMaximal :=
    hp.symm ▸ (inferInstance : (IsLocalRing.maximalIdeal (image R A i)).IsMaximal)
  let e := maximalQuotientResidueEquiv p
  have ha : e (Ideal.Quotient.mk p a) = algebraMap (image R A i) p.ResidueField a :=
    RingHom.congr_fun (maximalQuotientResidueEquiv_comp_quotient p) a
  change Ideal.quotEquivOfEq hp (e.symm (algebraMap (image R A i) p.ResidueField a)) =
    IsLocalRing.residue (image R A i) a
  rw [← ha, e.symm_apply_apply]
  exact Ideal.quotEquivOfEq_mk hp a

/-- The existing residue transition becomes the actual local-ring
residue map of the original inclusion under the canonical comparisons. -/
theorem imageResidueFieldEquiv_transition {i j : FGSubalgebra R A} (h : i ≤ j) :
    (imageResidueFieldEquiv R A j).toRingHom.comp
        (SubalgebraStages.residueTrans (images R A) (IsLocalRing.maximalIdeal A) h) =
      (@IsLocalRing.ResidueField.map (image R A i) (image R A j) _ _ _ _
        (Subalgebra.inclusion (image_mono R A h)).toRingHom
          (image_inclusion_isLocalHom R A h)).comp
          (imageResidueFieldEquiv R A i).toRingHom := by
  have : IsLocalHom (Subalgebra.inclusion (image_mono R A h)).toRingHom :=
    image_inclusion_isLocalHom R A h
  apply Ideal.ResidueField.ringHom_ext
  apply RingHom.ext
  intro a
  let ψ : IsLocalRing.ResidueField (image R A i) →+*
      IsLocalRing.ResidueField (image R A j) :=
    IsLocalRing.ResidueField.map (Subalgebra.inclusion (image_mono R A h)).toRingHom
  exact (congrArg (imageResidueFieldEquiv R A j)
    (SubalgebraStages.residueTrans_algebraMap
      (images R A) (IsLocalRing.maximalIdeal A) h a)).trans
    ((imageResidueFieldEquiv_algebraMap R A j
      (Subalgebra.inclusion (image_mono R A h) a)).trans
      ((IsLocalRing.ResidueField.map_residue
        (Subalgebra.inclusion (image_mono R A h)).toRingHom a).symm.trans
        (congrArg ψ (imageResidueFieldEquiv_algebraMap R A i a).symm)))

/-- The existing maximal-quotient equivalence with the actual cocone
vertex and native residue quotient fixed as its categorical endpoints. -/
def imageResidueVertexIso :
    (SubalgebraStages.residueCocone (images R A) (IsLocalRing.maximalIdeal A)).pt ≅
      CommRingCat.of (IsLocalRing.ResidueField A) :=
  (maximalQuotientResidueEquiv (IsLocalRing.maximalIdeal A)).symm.toCommRingCatIso

end AlgebraicGeometry.HenselianNoetherianImageStages
