/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PerfectOpenCoverSquare
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenCoverSeparability
public import Nyll.AlgebraicCurves.Models.Ramification.PerfectCurveEtaleOfRamification

/-! # Extension across the auxiliary proper fibre after killing ramification -/

@[expose] public section

noncomputable section

open CategoryTheory Limits CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicCurve

namespace EtaleFundamentalGroups

attribute [local instance] CurveModel.isIntegral CurveModel.isProper CurveModel.smooth

/-- When the actual compactification has ramification index one at all
places, the original cover is the pullback of that finite étale compactification. -/
theorem exists_finiteEtale_extension_of_actual_curve_square_of_index_eq_one
    {K E L : Type} [Field K] [IsAlgClosed K] [Field E] [Field L]
    [Algebra K E] [Algebra K L]
    (N : CurveModel K E) (P : CurveModel K L)
    {Y : Scheme} [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    (k : Y ⟶ N.C) [IsOpenImmersion k]
    (R : FiniteEtale Y) [IsConnected R]
    (e : P.C ⟶ N.C) (he : e ≫ N.toBase = P.toBase)
    [IsFinite e] (heSurj : Function.Surjective e)
    (l : R.left ⟶ P.C) [IsOpenImmersion l]
    (hl : l ≫ e = R.hom ≫ k)
    (hBoundary : ∀ y : P.C, y ∉ Set.range l ↔ e y ∉ Set.range k)
    (hIndex : ∀ w : Place K L,
      Place.ramificationIndexAlong (N.finiteCurveFieldMap P e he heSurj) w = 1) :
    ∃ V : FiniteEtale N.C, Nonempty ((FiniteEtale.pullback k).obj V ≅ R) := by
  let ψ := N.finiteCurveFieldMap P e he heSurj
  let hψ := N.finiteCurveFieldMap_integral P e he heSurj
  let : Algebra E L := algebraAlong ψ
  have : IsScalarTower K E L := isScalarTower_along ψ
  have : FiniteDimensional E L := N.finiteCurveFieldMap_finite P e he heSurj
  have : Algebra.IsSeparable E L :=
    separableAlong_openCover_of_actual_square N P k R e he heSurj l hl
  obtain ⟨e', _, _, hflat, hlfp, _, hgeneric, _, huniq⟩ :=
    N.exists_finite_flat_hom_of_algHom P ψ hψ (N.finiteCurveFieldMap_finite P e he heSurj)
  have hee' : e = e' := huniq e ((N.finiteCurveFieldMap_generic P e he heSurj).trans
    hgeneric.symm)
  have : Flat e := hee'.symm ▸ hflat
  have : LocallyOfFinitePresentation e := hee'.symm ▸ hlfp
  have : Etale e := N.finiteFlat_etale_of_ramificationIndex_eq_one_of_perfectField P e
    (N.finiteCurveFieldMap_generic P e he heSurj) hIndex
  have : IsFiniteEtale e := ⟨⟩
  have hrange : e ⁻¹ᵁ k.opensRange = l.opensRange := by
    ext y
    change e y ∈ Set.range k ↔ y ∈ Set.range l
    constructor
    · intro hy
      by_contra hnot
      exact (hBoundary y).mp hnot hy
    · intro hy
      by_contra hnot
      exact (hBoundary y).mpr hnot hy
  have H : IsPullback R.hom l k e :=
    IsOpenImmersion.isPullback R.hom l k e hl hrange
  let i : R.left ≅ pullback e k := H.flip.isoPullback
  have hi : i.hom ≫ pullback.snd e k = R.hom := H.flip.isoPullback_hom_snd
  let V : FiniteEtale N.C := FiniteEtale.mk e
  exact ⟨V, ⟨MorphismProperty.Over.isoMk i.symm ((Iso.inv_comp_eq i).mpr hi.symm)⟩⟩

end EtaleFundamentalGroups
