/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme

/-! # Vanishing on a pair of images covering a reduced scheme -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.image_le_zero_support {X Y : Scheme.{u}} {L : X.Modules}
    (line : IsInvertible L) (f : Y ⟶ X) (s : 𝟙_ X.Modules ⟶ L)
    (zero : (Scheme.Modules.pullback f).map s = 0) :
    Set.range f.base ⊆ ((zeroSchemeIdeal s).support : Set X) := by
  have killed : pullbackUnitHom f s = 0 := by
    erw [pullbackUnitHom_def, zero, Limits.comp_zero]
    rfl
  rintro _ ⟨y, rfl⟩
  change y ∈ (zeroSchemeIdeal s).support.preimage f.continuous
  rw [← Scheme.IdealSheafData.support_comap, line.comap_zeroSchemeIdeal, killed,
    zeroSchemeIdeal_zero, Scheme.IdealSheafData.support_bot]
  trivial

theorem IsInvertible.eq_zero_of_pullback_map_eq_zero_of_isReduced
    {X Y₁ Y₂ : Scheme.{u}} [IsReduced X] (i₁ : Y₁ ⟶ X) (i₂ : Y₂ ⟶ X)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (hcover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L)
    (σ : 𝟙_ X.Modules ⟶ L)
    (h₁ : (Scheme.Modules.pullback i₁).map σ = 0) (h₂ : (Scheme.Modules.pullback i₂).map σ = 0) :
    σ = 0 := by
  let s : 𝟙_ X.Modules ⟶ L := σ
  have cover := Set.union_subset (hL.image_le_zero_support i₁ s h₁)
    (hL.image_le_zero_support i₂ s h₂)
  rw [hcover] at cover
  have full : (zeroSchemeIdeal s).support = ⊤ := top_unique fun x _ => cover (Set.mem_univ x)
  exact hL.eq_zero_of_zeroSchemeIdeal_eq_bot s (Scheme.IdealSheafData.support_eq_top_iff.mp full)

end AlgebraicGeometry.Scheme.Modules
