/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.InvertiblePullback
public import Nyll.SchemeTheory.ProjectiveSpace.AmpleComplement
import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
import StacksFrontier.AlgebraicGeometry.NonvanishingSpelling.Trivialize
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

/-!
# Support of the first Chern class

A section frames its line bundle on the complement of its zero scheme.
Consequently its rational Kummer class vanishes there. This is the
support condition used by the divisor trace identity.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules
open EtaleCohomology.Classical

namespace EtaleCohomology

variable {K : Type u} [Field K] [IsAlgClosed K] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {L : X.Modules} (hL : IsInvertible L)

/-- Restricting the class to a nonempty open on which the bundle admits
a frame gives zero. -/
theorem rationalInvertibleModuleCycleClass_eq_zero_on_frame
    (U : X.Opens) [Nonempty U] (s : Γ(L, ⊤)) (hs : IsFrameOn s U) :
    rationalEllAdicCohomologyPullback ℓ U.ι 2 (rationalInvertibleModuleCycleClass c ℓ hℓ hL) =
      0 := by
  have : Nonempty U.toScheme := ‹Nonempty U›
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨e⟩ := hs.nonempty_pullback_iso_unit U le_top le_rfl
  rw [rationalInvertibleModuleCycleClass_pullback U.ι hL,
    rationalInvertibleModuleCycleClass_iso _ _ _ (hL.pullback U.ι)
      (Scheme.Modules.IsInvertible.unit U.toScheme) e]
  unfold rationalInvertibleModuleCycleClass
  rw [invertibleModuleMultiplicativeGroupH1_unit, map_zero]

/-- A nonzero section exhibits the geometric divisor supporting the class. -/
theorem exists_openComplement_cycleClass_eq_zero (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ U : X.Opens, Set.range U.ι.base =
        (Set.range (@AlgebraicGeometry.zeroScheme X L hL.stacksLine s).subschemeι.base)ᶜ ∧
      rationalEllAdicCohomologyPullback ℓ U.ι 2 (rationalInvertibleModuleCycleClass c ℓ hℓ hL) =
        0 := by
  let : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL.stacksLine
  let : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property L := hL.stacksLine
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  let U := Stacks.NonvanishingOpen.nonvanishingOpen X L s
  have he : Set.range U.ι.base =
      (Set.range (@AlgebraicGeometry.zeroScheme X L hL.stacksLine s).subschemeι.base)ᶜ := by
    rw [Scheme.Opens.range_ι, Scheme.IdealSheafData.range_subschemeι]
    exact Set.ext (mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s)
  have hn := nonempty_nonvanishingLocus_of_ne_zero L s hs
  rw [nonvanishingLocus_sectionsOfTop_eq] at hn
  obtain ⟨x, hx⟩ := hn
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  exact ⟨U, he, rationalInvertibleModuleCycleClass_eq_zero_on_frame c ℓ hℓ hL U s
    (fun _ _ j => Stacks.NonvanishingSpelling.bijective_smul X L s j)⟩

/-- For an ample bundle on a proper scheme the open on which the section
trivializes the bundle is affine. -/
theorem exists_affineComplement_cycleClass_eq_zero [UniversallyClosed c]
    (ha : @IsAmple X L hL.stacksLine) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    ∃ U : X.Opens, IsAffineOpen U ∧ Set.range U.ι.base =
        (Set.range (@AlgebraicGeometry.zeroScheme X L hL.stacksLine s).subschemeι.base)ᶜ ∧
      rationalEllAdicCohomologyPullback ℓ U.ι 2 (rationalInvertibleModuleCycleClass c ℓ hℓ hL) =
        0 := by
  let : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := hL.stacksLine
  obtain ⟨U, hu, hz⟩ := exists_openComplement_cycleClass_eq_zero c ℓ hℓ hL s hs
  obtain ⟨V, hv, he⟩ := exists_affineOpen_complement_zeroScheme c L ha s
  refine ⟨U, ?_, hu, hz⟩
  rw [Scheme.Opens.range_ι] at hu he
  have e : U = V := SetLike.coe_injective (hu.trans he.symm)
  exact e.symm ▸ hv

end EtaleCohomology
