/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Points.Places
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverSectional
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.ClosedPointRangeStalkEq
public import Nyll.AlgebraicCurves.Models.LocalGeometry.EqRangeStalkEq
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve

/-!
# Boundary sections as an embedding into the places of the curve

Compose the embedding of the index set into closed points with the canonical
closed-point equivalence of the given smooth proper curve.
-/

public section

universe u w

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem _root_.AlgebraicCurve.exists_embedding_place_range_eq_compl_placesOf_of_isSectional
    {k : Type u} [Field k] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover) (c : X ⟶ Spec
      (CommRingCat.of k))
    [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c]
    {ι : Type w} (σ : ι → (Spec (CommRingCat.of k) ⟶ X)) (hσ : 𝒱.IsSectional c σ) :
    let := (AlgebraicCurve.baseToFunctionField c).toAlgebra
    ∃ p : ι ↪ AlgebraicCurve.Place k X.functionField,
      Set.range p = (AlgebraicCurve.placesOf c 𝒱.U1)ᶜ ∧
      ∀ i, (algebraMap (X.presheaf.stalk ((σ i).base (IsLocalRing.closedPoint k)))
        X.functionField).range =
        (p i).toValuationSubring.toSubring := by
  intro base
  let M := CurveModel.ofSmoothProperCurve c
  let x (i : ι) := (σ i).base (IsLocalRing.closedPoint k)
  have image (i : ι) : Set.range (σ i).base = {x i} :=
    Set.range_eq_singleton_iff.mpr fun z => congrArg (σ i).base (Subsingleton.elim z _)
  have closed (i : ι) : x i ∈ closedPoints X := by
    have : IsClosedImmersion (σ i ≫ c) := by
      rw [hσ.comp_eq]
      infer_instance
    have : IsClosedImmersion (σ i) := IsClosedImmersion.of_comp (σ i) c
    apply mem_closedPoints_iff.mpr
    rw [← image]
    exact (σ i).isClosedEmbedding.isClosed_range
  let pts : ι ↪ closedPoints X :=
    ⟨fun i => ⟨x i, closed i⟩, by
      intro i j eq
      by_contra ne
      have same : x i = x j := congrArg Subtype.val eq
      have both := hσ.pairwise_disjoint ne
      dsimp only at both
      rw [image, image, same] at both
      exact Set.disjoint_left.mp both (Set.mem_singleton _) (Set.mem_singleton _)⟩
  have boundary (z : X) : z ∉ 𝒱.U1 ↔ ∃ i, z = x i := by
    change z ∈ (𝒱.U1 : Set X)ᶜ ↔ _
    simp only [hσ.compl_eq_iUnion, image, Set.mem_iUnion, Set.mem_singleton_iff]
  let p := pts.trans M.placeEquiv.toEmbedding
  have stalk (i : ι) : (algebraMap (X.presheaf.stalk (x i)) X.functionField).range =
      (p i).toValuationSubring.toSubring := M.range_stalk_eq (pts i)
  refine ⟨p, Set.ext fun v => ?_, stalk⟩
  obtain ⟨z, hz, hv⟩ := exists_closedPoint_range_stalk_eq c v
  constructor
  · rintro ⟨i, rfl⟩ ⟨y, hy, _, ey⟩
    exact (boundary y).mpr ⟨i, eq_of_range_stalk_eq c y _ (ey.trans (stalk i).symm)⟩ hy
  · intro off
    obtain ⟨i, rfl⟩ := (boundary z).mp fun hzU => off ⟨z, hzU, hz, hv⟩
    exact ⟨i, Place.ext (ValuationSubring.toSubring_injective ((stalk i).symm.trans hv))⟩
