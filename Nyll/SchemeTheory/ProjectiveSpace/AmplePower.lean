/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import Nyll.SchemeTheory.Modules.Frames.FrameDescent
import Nyll.SchemeTheory.Modules.Tensor.TensorSections
import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
import StacksFrontier.AlgebraicGeometry.AmplePositivePower.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Curve.NonpositiveDegreeSection

/-!
# Positive powers of ample bundles on proper varieties

The affine opens in the definition of ampleness yield a nonzero
section of a positive tensor power. In positive dimension no such
power can be trivial, since its global frame would make the variety
affine. Both assertions use the natural tensor powers of scheme modules.
-/

public section

universe u

open CategoryTheory
open MonoidalCategory hiding IsInvertible

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

/-- Compare the tensor powers used in the definition of ampleness with
the natural powers of an object of the monoidal category. -/
theorem nonempty_tensorPowModule_iso (L : X.Modules) [Stacks.Ample.IsInvertibleModule X L]
    (d : ℕ) : Nonempty (Stacks.Ample.tensorPowModule X L (d : ℤ) ≅ L.tensorPow d) := by
  induction d with
  | zero => exact ⟨Stacks.Ample.tensorPowModuleZeroIso X L⟩
  | succ d ih =>
    obtain ⟨e⟩ := ih
    exact ⟨e ⊗ᵢ Iso.refl L⟩

/-- A nonempty scheme has a nonzero global section of some positive power
of any ample invertible module. -/
theorem exists_tensorPow_hom_ne_zero_of_isAmple [Nonempty X] (hL : IsInvertible L)
    (ha : @IsAmple X L hL.stacksLine) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : 𝟙_ X.Modules ⟶ L.tensorPow d, s ≠ 0 := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨d, hd, s, U, hu, hx, -⟩ := ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha).2 x
  let M := Stacks.Ample.tensorPowModule X L (d : ℤ)
  have hs : s ≠ 0 := by
    have h := eval_top_ne_zero_of_mem_nonvanishingLocus M
      (Stacks.SheafOfModules.sectionsOfTop M s) (x := x) (by
        rw [nonvanishingLocus_sectionsOfTop_eq, ← hu]
        exact hx)
    exact fun h0 => h ((Stacks.SheafOfModules.sectionsOfTop_eval_top
      (X := X.toRingedSpace) M s).trans h0)
  obtain ⟨t, ht⟩ := exists_hom_ne_zero M s hs
  obtain ⟨e⟩ := nonempty_tensorPowModule_iso L d
  exact ⟨d, hd, t ≫ e.hom, fun hz => ht ((cancel_mono e.hom).mp
    (hz.trans (Limits.zero_comp).symm))⟩

/-- No positive tensor power on a positive-dimensional proper integral
variety can be both ample and trivial. -/
theorem not_nonempty_tensorPow_iso_unit_of_isAmple {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [IsProper p] [IsIntegral X]
    (hdim : 0 < topologicalKrullDim X) (hL : IsInvertible L)
    (ha : @IsAmple X L hL.stacksLine) (d : ℕ) (hd : 0 < d) :
    ¬ Nonempty (L.tensorPow d ≅ 𝟙_ X.Modules) := by
  let : Stacks.Ample.IsInvertibleModule X L := hL.stacksLine
  let M := Stacks.Ample.tensorPowModule X L (d : ℤ)
  have hM : Stacks.Ample.IsAmple X M :=
    Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L d hd
      ((Stacks.AmpleBridge.isAmple_iff_isAmple X L).mpr ha)
  rintro ⟨e⟩
  obtain ⟨b⟩ := nonempty_tensorPowModule_iso L d
  let t : 𝟙_ X.Modules ≅ M := e.symm ≪≫ b.symm
  let s := t.hom.app ⊤ (unitSection ⊤)
  have hs : IsFrameOn s ⊤ := (isFrameOn_unitSection (X := X) (U := ⊤) ⊤).map_iso t
  have hu : Stacks.NonvanishingOpen.nonvanishingOpen X M s = ⊤ :=
    top_unique fun x hx => nonvanishing_of_frame hs hx
  have hc := Stacks.SectionRingProjMorphism.ToSpecZero.universallyClosed_toSpecΓ p
  have hf := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple
    M hM hc s
  rw [hu] at hf
  have : IsAffine X := isAffine_of_isAffineOpen_top X hf
  have : IsVariety k p := { toIsIntegral := inferInstance }
  exact hdim.ne' (topologicalKrullDim_eq_zero_of_isAffine k p)

end AlgebraicGeometry.Scheme.Modules
