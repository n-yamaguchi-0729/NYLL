/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.ClosedPointRangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq

import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq

/-!
# Restricting places centered in an open set

The image of a closed center represents the restricted place. The converse
uses properness to find the center upstairs and separatedness for uniqueness.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

open AlgebraicCurves.Models.Proofs
open GermToFunctionField_app_eq_of_fromSpecStalk_comp_eq.AlgebraicCurve.GlueAux
  (comp_algebraMap_stalk_eq)

private theorem eq_restrictAlong_of_range_stalk_eq
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsIntegral Y] (π : Y ⟶ X)
    (φ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      X.functionField →ₐ[K] Y.functionField)
    (hφ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      φ.toRingHom.IsIntegral)
    (hφπ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      Y.fromSpecStalk (genericPoint Y) ≫ π =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
    (y : Y) :
    let := (baseToFunctionField cX).toAlgebra
    let := (baseToFunctionField cY).toAlgebra
    ∀ (w : Place K Y.functionField) (v : Place K X.functionField),
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range = w.toValuationSubring.toSubring →
      (algebraMap (X.presheaf.stalk (π y)) X.functionField).range = v.toValuationSubring.toSubring →
      v = Place.restrictAlong φ hφ w := by
  intro baseX baseY w v atY atX
  refine Place.eq_of_toValuationSubring_le fun x hx => ?_
  have hx' : x ∈ (algebraMap (X.presheaf.stalk (π y)) X.functionField).range :=
    atX.symm ▸ (show x ∈ v.toValuationSubring.toSubring from hx)
  obtain ⟨t, rfl⟩ := RingHom.mem_range.mp hx'
  change φ.toRingHom.comp (algebraMap (X.presheaf.stalk (π y)) X.functionField) t ∈
    w.toValuationSubring.toSubring
  rw [← atY, comp_algebraMap_stalk_eq π _ hφπ y]
  exact ⟨(π.stalkMap y).hom t, rfl⟩

private theorem image_center
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
    (π : Y ⟶ X) [UniversallyClosed π]
    (φ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      X.functionField →ₐ[K] Y.functionField)
    (hφ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      φ.toRingHom.IsIntegral)
    (hφπ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      Y.fromSpecStalk (genericPoint Y) ≫ π =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
    (y : Y) (hy : IsClosed ({y} : Set Y)) :
    let := (baseToFunctionField cX).toAlgebra
    let := (baseToFunctionField cY).toAlgebra
    ∀ w : Place K Y.functionField,
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range = w.toValuationSubring.toSubring →
      IsClosed ({π y} : Set X) ∧
        (algebraMap (X.presheaf.stalk (π y)) X.functionField).range =
          (Place.restrictAlong φ hφ w).toValuationSubring.toSubring := by
  intro baseX baseY w hw
  have closed : IsClosed ({π y} : Set X) := by
    simpa only [Set.image_singleton] using π.isClosedMap _ hy
  obtain ⟨v, hv⟩ := exists_place_range_stalk_eq cX (π y) closed
  have eq := eq_restrictAlong_of_range_stalk_eq cX cY π φ hφ hφπ y w v hw hv
  exact ⟨closed, hv.trans (congrArg (fun z => z.toValuationSubring.toSubring) eq)⟩

theorem _root_.AlgebraicCurve.placesOf_preimage_subset_preimage_restrictAlong_placesOf
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX]
    (π : Y ⟶ X) [UniversallyClosed π]
    (φ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      X.functionField →ₐ[K] Y.functionField)
    (hφ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      φ.toRingHom.IsIntegral)
    (hφπ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      Y.fromSpecStalk (genericPoint Y) ≫ π =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
    (U : X.Opens) :
    let := (baseToFunctionField cX).toAlgebra
    let := (baseToFunctionField cY).toAlgebra
    placesOf cY (π ⁻¹ᵁ U) ⊆ (Place.restrictAlong φ hφ) ⁻¹' placesOf cX U := by
  rintro baseX baseY w ⟨y, hy, closed, hw⟩
  exact ⟨π y, hy, image_center cX cY π φ hφ hφπ y closed w hw⟩

theorem _root_.AlgebraicCurve.preimage_restrictAlong_placesOf_subset_placesOf_preimage
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsIntegral Y] [IsSeparated cX] [SmoothOfRelativeDimension 1 cX]
    [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (π : Y ⟶ X) [UniversallyClosed π]
    (φ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      X.functionField →ₐ[K] Y.functionField)
    (hφ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      φ.toRingHom.IsIntegral)
    (hφπ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      Y.fromSpecStalk (genericPoint Y) ≫ π =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
    (U : X.Opens) :
    let := (baseToFunctionField cX).toAlgebra
    let := (baseToFunctionField cY).toAlgebra
    (Place.restrictAlong φ hφ) ⁻¹' placesOf cX U ⊆ placesOf cY (π ⁻¹ᵁ U) := by
  rintro baseX baseY w ⟨x, hx, _, hw⟩
  obtain ⟨y, closed, hy⟩ := exists_closedPoint_range_stalk_eq cY w
  have image := (image_center cX cY π φ hφ hφπ y closed w hy).2
  have center := eq_of_range_stalk_eq cX (π y) x (image.trans hw.symm)
  subst x
  exact ⟨y, hx, closed, hy⟩

theorem _root_.AlgebraicCurve.placesOf_preimage_eq_preimage_restrictAlong_placesOf
    {K : Type u} [Field K] {X Y : Scheme.{u}}
    (cX : X ⟶ Spec (CommRingCat.of K)) (cY : Y ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsIntegral Y] [IsSeparated cX] [SmoothOfRelativeDimension 1 cX]
    [IsProper cY] [SmoothOfRelativeDimension 1 cY]
    (π : Y ⟶ X) [UniversallyClosed π]
    (φ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      X.functionField →ₐ[K] Y.functionField)
    (hφ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      φ.toRingHom.IsIntegral)
    (hφπ : letI := (baseToFunctionField cX).toAlgebra
      letI := (baseToFunctionField cY).toAlgebra
      Y.fromSpecStalk (genericPoint Y) ≫ π =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
    (U : X.Opens) :
    letI := (baseToFunctionField cX).toAlgebra
    letI := (baseToFunctionField cY).toAlgebra
    placesOf cY (π ⁻¹ᵁ U) = (Place.restrictAlong φ hφ) ⁻¹' placesOf cX U := by
  apply Set.Subset.antisymm
  · exact placesOf_preimage_subset_preimage_restrictAlong_placesOf cX cY π φ hφ hφπ U
  · exact preimage_restrictAlong_placesOf_subset_placesOf_preimage cX cY π φ hφ hφπ U
