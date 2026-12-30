/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
public import Nyll.SchemeTheory.FunctionFields.Functoriality
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
import Nyll.SchemeTheory.LocalGeometry.SpecializationStalkMap

/-!
# Function fields of morphisms factoring through a stalk spectrum

An injective map out of an integral scheme's stalk gives a dominant
morphism from the spectrum of its target back to the scheme.  The induced
function-field map restricts to the original ring map on that stalk.
-/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

private theorem eqToHom_stalk_eq_stalkCongr
    (Z : Scheme.{u}) {z z' : Z} (h : z = z') :
    eqToHom (congrArg (fun w ↦ Z.presheaf.stalk w) h) =
      (Z.presheaf.stalkCongr (.of_eq h)).hom := by
  subst z'
  exact (Z.presheaf.stalkSpecializes_refl z).symm

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

/-- A prime of a stalk is the kernel of evaluation in the residue field of its image.
Its image is the generic point exactly when the prime is zero. -/
theorem exists_fromSpecStalk_specializes_and_mem_iff_residue_eq_zero_and_eq_genericPoint_iff
    {X : Scheme.{u}} [IsIntegral X] (x : X) (P : Ideal (X.presheaf.stalk x)) [hP : P.IsPrime] :
    ∃ hη : (X.fromSpecStalk x).base ⟨P, hP⟩ ⤳ x,
      (∀ b : X.presheaf.stalk x,
        b ∈ P ↔ X.residue ((X.fromSpecStalk x).base ⟨P, hP⟩) ((X.presheaf.stalkSpecializes hη).hom
          b) = 0) ∧
      ((X.fromSpecStalk x).base ⟨P, hP⟩ = genericPoint X ↔ P = ⊥) := by
  let q : Spec (X.presheaf.stalk x) := ⟨P, hP⟩
  have hq : X.fromSpecStalk x q ⤳ x :=
    ((IsLocalRing.specializes_closedPoint q).map (X.fromSpecStalk x).continuous).trans
      (specializes_of_eq (X.fromSpecStalk_closedPoint (x := x)))
  refine ⟨hq, fun b => ?_, ?_⟩
  · change b ∈ q.asIdeal ↔ IsLocalRing.residue (X.presheaf.stalk (X.fromSpecStalk x q))
      ((X.presheaf.stalkSpecializes hq).hom b) = 0
    rw [IsLocalRing.residue_eq_zero_iff]
    change b ∈ q.asIdeal ↔
      b ∈ (IsLocalRing.maximalIdeal (X.presheaf.stalk (X.fromSpecStalk x q))).comap
      (X.presheaf.stalkSpecializes hq).hom
    rw [Scheme.comap_maximalIdeal_stalkSpecializes_fromSpecStalk x q hq]
  · have hη : X.fromSpecStalk x (⊥ : PrimeSpectrum (X.presheaf.stalk x)) = genericPoint X := by
      rw [← genericPoint_eq_bot_of_affine (X.presheaf.stalk x)]
      exact AlgebraicGeometry.fromSpecStalk_genericPoint x
    change X.fromSpecStalk x q = genericPoint X ↔ q.asIdeal = ⊥
    erw [← hη, (X.fromSpecStalk x).isEmbedding.injective.eq_iff, PrimeSpectrum.ext_iff,
      PrimeSpectrum.asIdeal_bot]

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Hom

/-- An injective map from a stalk of an integral scheme defines a dominant
morphism from the target spectrum back to the scheme. -/
theorem denseRange_specMap_comp_fromSpecStalk_of_injective
    {X : Scheme.{u}} [IsIntegral X] (x : X)
    {S : Type u} [CommRing S] [IsDomain S]
    (phi : X.presheaf.stalk x →+* S) (hphi : Function.Injective phi) :
    DenseRange
      (Spec.map (CommRingCat.ofHom phi) ≫ X.fromSpecStalk x) := by
  have hgeneric :
      (Spec.map (CommRingCat.ofHom phi) ≫ X.fromSpecStalk x)
          (genericPoint (Spec (.of S))) = genericPoint X := by
    change X.fromSpecStalk x
      (Spec.map (CommRingCat.ofHom phi)
        (genericPoint (Spec (.of S)))) = genericPoint X
    rw [AlgebraicGeometry.map_genericPoint_Spec_map (CommRingCat.ofHom phi) hphi]
    exact AlgebraicGeometry.fromSpecStalk_genericPoint x
  rw [DenseRange, dense_iff_closure_eq]
  apply Set.Subset.antisymm
  · exact Set.subset_univ _
  · rw [← (genericPoint_spec X).def]
    apply closure_mono
    rintro _ rfl
    exact ⟨genericPoint (Spec (.of S)), hgeneric⟩

/-- The function-field map of a morphism presented by an injective map out
of a stalk restricts to that ring map, followed by the canonical map to the
target fraction field. -/
theorem functionFieldMap_comp_stalkFunctionField_of_injective
    {X : Scheme.{u}} [IsIntegral X] (x : X)
    {S : Type u} [CommRing S] [IsDomain S]
    (phi : X.presheaf.stalk x →+* S) (hphi : Function.Injective phi) :
    let g := Spec.map (CommRingCat.ofHom phi) ≫ X.fromSpecStalk x
    let hg : DenseRange g :=
      denseRange_specMap_comp_fromSpecStalk_of_injective x phi hphi
    let : Algebra S (Spec (.of S)).functionField :=
      AlgebraicGeometry.instAlgebraCarrierFunctionFieldSpec (.of S)
    (g.denseFieldMap hg).comp
        (algebraMap (X.presheaf.stalk x) X.functionField) =
      (algebraMap S (Spec (.of S)).functionField).comp phi := by
  intro g hg functionFieldAlgebra
  have : IsDominant g := ⟨hg⟩
  let lhs : X.presheaf.stalk x →+* (Spec (.of S)).functionField :=
    (g.denseFieldMap hg).comp
      (algebraMap (X.presheaf.stalk x) X.functionField)
  let rhs : X.presheaf.stalk x →+* (Spec (.of S)).functionField :=
    (algebraMap S (Spec (.of S)).functionField).comp phi
  change lhs = rhs
  have hspec : Spec.map (CommRingCat.ofHom lhs) =
      Spec.map (CommRingCat.ofHom rhs) := by
    apply (cancel_mono (X.fromSpecStalk x)).mp
    dsimp only [lhs, rhs]
    rw [show
      CommRingCat.ofHom
          ((g.denseFieldMap hg).comp
              (algebraMap (X.presheaf.stalk x) X.functionField)) =
        CommRingCat.ofHom
            (algebraMap (X.presheaf.stalk x) X.functionField) ≫
          CommRingCat.ofHom (g.denseFieldMap hg) by rfl]
    rw [show
      CommRingCat.ofHom
          ((algebraMap S (Spec (.of S)).functionField).comp phi) =
        CommRingCat.ofHom phi ≫
          CommRingCat.ofHom
            (algebraMap S (Spec (.of S)).functionField) by rfl]
    rw [Spec.map_comp, Spec.map_comp]
    simp only [Category.assoc]
    rw [show
      CommRingCat.ofHom
          (algebraMap (X.presheaf.stalk x) X.functionField) =
        X.presheaf.stalkSpecializes (genericPoint_specializes x) by rfl]
    rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    rw [show
      Spec.map (CommRingCat.ofHom
          (algebraMap S (Spec (.of S)).functionField)) =
        (Spec (.of S)).fromSpecStalk (genericPoint (Spec (.of S))) from
      (Spec.fromSpecStalk_eq' (.of S) (genericPoint (Spec (.of S)))).symm]
    exact AlgebraicGeometry.functionFieldMap_fromSpecStalk g
  have hhom :
      CommRingCat.Hom.hom (CommRingCat.ofHom lhs) =
        CommRingCat.Hom.hom (CommRingCat.ofHom rhs) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  exact hhom

end AlgebraicGeometry.Scheme.Hom

end
