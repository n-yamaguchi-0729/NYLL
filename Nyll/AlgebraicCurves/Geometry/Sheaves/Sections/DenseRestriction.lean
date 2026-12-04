/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme

/-! # Restriction of invertible-module sections to a dense image -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

/-- A section of an invertible module on a reduced scheme is determined by
its pullback to a scheme with dense image. In particular the coordinate
on the affine complement determines the global inverse-ideal section. -/
theorem pullbackSection_injective_of_denseRange
    {X Y : Scheme.{u}} [IsReduced X] (f : Y ⟶ X) (hf : DenseRange f)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) :
    Function.Injective (pullbackSection (M := L) f) := by
  intro s t h
  have hz : pullbackSection f (s - t) = 0 := by
    rw [pullbackSection_sub, h, sub_self]
  let J := zeroSchemeIdeal (s - t)
  have hcomap : J.comap f = ⊥ := by
    change (zeroSchemeIdeal (s - t)).comap f = ⊥
    rw [hL.comap_zeroSchemeIdeal f (s - t), hz, zeroSchemeIdeal_zero]
  have hpre : J.support.preimage f.continuous = ⊤ := by
    rw [← Scheme.IdealSheafData.support_comap, hcomap, Scheme.IdealSheafData.support_bot]
  have hrange : Set.range f ⊆ (J.support : Set X) := by
    rintro _ ⟨y, rfl⟩
    change y ∈ J.support.preimage f.continuous
    rw [hpre]
    trivial
  have hsupport : J.support = ⊤ := by
    apply le_antisymm le_top
    intro x _
    exact (J.support.isClosed.closure_subset_iff.mpr hrange) (hf x)
  exact sub_eq_zero.mp ((hL.zeroSchemeIdeal_eq_bot_iff (s - t)).mp
    (Scheme.IdealSheafData.support_eq_top_iff.mp hsupport))

end AlgebraicGeometry.Scheme.Modules
