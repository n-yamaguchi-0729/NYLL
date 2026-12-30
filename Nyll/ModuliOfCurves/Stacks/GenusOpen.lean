/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.StableOpen
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesSmallOpenSubstack
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesGenus
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesSmoothH0Open
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilyFibreGenusRank

/-!
# Openness of the smooth genus locus

First use the open of smooth families with universally trivial direct
image of the structure sheaf. Inside it, impose the genus using the
clopen decomposition of Tag 0E83. This works also in genus zero and
one.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

universe u w

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g : ℕ)

attribute [local instance] Space.pointTopology

/-- In a smooth family with universally trivial direct image, the rank
of the first higher direct image detects the genus of every fiber. -/
theorem smoothRank_iff (F : CurveFamily B hZ) :
    IsSmoothH0FamilyOfFibreGenus B hZ g F ↔
      IsSmoothDimOneFamily B hZ F ∧ HasUniversallyBijectiveGlobalFunctions B hZ F ∧
        CurveFamily.HasGenus B hZ F g := by
  have rank (h : HasUniversallyBijectiveGlobalFunctions B hZ F) :=
    F.hasFieldPointFibreGenus_iff_hasGenus_of_bijective_algebraMap_fibre
      (CurveFamily.bijective_algebraMap_fibre_of_hasUniversallyBijectiveGlobalFunctions h) g
  exact ⟨fun h => ⟨h.1.1, h.1.2, (rank h.1.2).mp h.2⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, (rank h.2.1).mpr h.2.2⟩⟩

/-- The rank description of the smooth genus-`g` locus is open in all families of curves. -/
theorem smoothRankOpen :
    IsOpenCurvesLocus B hZ (fun F => IsSmoothH0Family B hZ F ∧ CurveFamily.HasGenus B hZ F g) := by
  refine IsOpenCurvesLocus.of_points_of_isOpenCurvesLocus
    (isOpenCurvesLocus_isSmoothH0Family_of CurveFamily.isOpenCurvesLocus_isH01CurveFamily)
    (fun _ h => h.1) fun G hG => ?_
  have hg := CurveFamily.bijective_algebraMap_fibre_of_hasUniversallyBijectiveGlobalFunctions hG.2
  have hc := G.isClopen_fibreGenusLocus_and_pairwise_disjoint_and_iUnion_eq_univ hg
  refine ⟨CurveFamily.fibreGenusLocus B hZ G g, (hc.1 g).isOpen, fun F a => ?_⟩
  have hF := CurveFamily.isSmoothH0Family_of_hom B hZ a hG
  have hf := CurveFamily.bijective_algebraMap_fibre_of_hasUniversallyBijectiveGlobalFunctions hF.2
  rw [and_iff_right hF, ← F.hasFieldPointFibreGenus_iff_hasGenus_of_bijective_algebraMap_fibre hf,
    F.hasFieldPointFibreGenus_iff_fibreGenusLocus_eq_univ hf, ← G.preimage_fibreGenusLocus hg a hf,
    Set.preimage_eq_univ_iff]

/-- Apply algebraicity of the stack of curves to the genus open and
the ordered configurations. -/
theorem Mgn_of_curves (B : BigFppfSite.{u}) (hZ : B.Contains integerBase)
    (h : IsAlgebraicStack.{u, w} B integerBase hZ (curvesFiberedCategory B hZ).val) (g n : ℕ) :
    IsAlgebraicStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  Mgn_isAlgebraicStack_of_open B hZ g h
    (curvesSmallOpenSubstack B hZ h (smoothRankOpen B hZ g))
    (smoothRank_iff B hZ g)
    (curvesSmallOpenSubstack_property_iff B hZ h (smoothRankOpen B hZ g)) n

end Nyll.ModuliOfCurves
