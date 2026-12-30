/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Smooth
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityPostcomp
public import StacksFrontier.AlgebraicGeometry.Stacks.Substack
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverFullSubcategory

/-!
# From the stable open to smooth pointed curves

The open of the small model is compared over the site with the
large category in Tag 0E82. The hypotheses separate the rank comparison
of Tag 0E83, the defining property of the smooth open and the two facts
from Tag 0E9C used for the DM assertion. No smoothness or properness
of the stable compactification is needed for this implication.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

universe u w

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g : ℕ)
  (h : IsAlgebraicStack.{u, w} B integerBase hZ (curvesFiberedCategory B hZ).val)
  (U : OpenSubstack (curvesAlgebraicStack B hZ h))
  (h83 : ∀ F : CurveFamily B hZ, IsSmoothH0FamilyOfFibreGenus B hZ g F ↔
    IsSmoothDimOneFamily B hZ F ∧ HasUniversallyBijectiveGlobalFunctions B hZ F ∧
      CurveFamily.HasGenus B hZ F g)
  (hU : ∀ F : CurveFamily B hZ,
    U.property ((curvesSmallEquivalenceOver B hZ).hom.functor.obj F) ↔
      IsSmoothH0Family B hZ F ∧ CurveFamily.HasGenus B hZ F g)

local notation "X" => curvesAlgebraicStack B hZ h
local notation "E" => curvesSmallEquivalenceOver B hZ
local notation "A" => fullSubcategoryAlgebraicStack X U.property U.isAlgebraic

/-- The open cut out by the rank of the first higher direct image models Tag 0E82. -/
def smoothOpenEquivalence :
    StacksRepresentableCFG.EquivalenceOver
      (moduliSmoothCurvesOfGenus B hZ g).val.p (A).val.val.p := by
  have heq : U.property.inverseImage (E).hom.functor =
      IsSmoothH0FamilyOfFibreGenus B hZ g := by
    funext F
    exact propext ((hU F).trans (and_assoc.trans (h83 F).symm))
  change StacksRepresentableCFG.EquivalenceOver
    ((show ObjectProperty _ from IsSmoothH0FamilyOfFibreGenus B hZ g).ι ⋙
      curvesProjectionOver B hZ) _
  rw [← heq]
  exact @StacksRepresentableCFG.EquivalenceOver.fullSubcategory _ _ _ _ _ _ _ _
    (E).symm U.property U.strictlyFull

include h83 hU

/-- The rank description as an open already suffices for algebraicity at every genus. -/
theorem Mgn_isAlgebraicStack_of_open (n : ℕ) :
    IsAlgebraicStack.{u, w} B integerBase hZ (Mgn B hZ g n).val :=
  Mgn_isAlgebraicStack B hZ g n
    (isAlgebraicStack_of_equivalenceOver B integerBase hZ (𝒳 := (A).val.val)
      (smoothOpenEquivalence B hZ g h U h83 hU).symm U.isAlgebraic)

variable (V : OpenSubstack (curvesAlgebraicStack B hZ h))

local notation "D" => fullSubcategoryAlgebraicStack X V.property V.isAlgebraic

/-- When the smooth open lies in a DM open, such as the stable locus in Tag 0E9C,
the moduli category with any finite number of ordered labels is DM. -/
theorem Mgn_isDM_of_stableOpen (hle : U.property ≤ V.property)
    (hV : IsDeligneMumfordStack.{u, w} B integerBase hZ (D).val.val) (n : ℕ) :
    IsDeligneMumfordStack.{u, w} B integerBase hZ (Mgn B hZ g n).val := by
  let j : (A).val ⟶ (D).val := Bicategory.InducedBicategory.mkHom
    { toFunctor := ObjectProperty.ιOfLE hle, w := rfl }
  have hj : Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ j.hom :=
    isRepresentableByAlgebraicSpaces_of_postcomp B integerBase hZ
      (𝒳 := (D).val) (𝒴 := (A).val) (𝒵 := (X).val)
      (fullSubcategoryBasedInclusion X V.property) (fullSubcategoryBasedInclusion X U.property)
      j.hom (Iso.refl _) V.isOpenImmersion.1 U.isOpenImmersion.1
  have hdm := dm_of_representable B integerBase hZ j hj hV
  apply Mgn_isDM B hZ g n
  exact isDeligneMumfordStackUniv_of_equivalenceOver B integerBase hZ (𝒳 := (A).val.val)
    (smoothOpenEquivalence B hZ g h U h83 hU).symm
    ((isDeligneMumfordStackUniv_iff_isDeligneMumfordStack B integerBase hZ _).mpr hdm)

end Nyll.ModuliOfCurves
