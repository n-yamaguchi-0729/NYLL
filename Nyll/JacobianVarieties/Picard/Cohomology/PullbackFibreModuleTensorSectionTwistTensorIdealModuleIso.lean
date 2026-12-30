/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Tactic.Ext
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleIsFrameOnApp
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealZeroSchemeIdealInvModuleSection
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackTensorInvModulePowTensorModuleIso

/-! # The marked twist on a disjoint fibre -/

@[expose] public section

namespace AlgebraicGeometry.RelPicard

universe u

open CategoryTheory CategoryTheory.Limits NeronModelInfra MonoidalCategory AlgebraicCurve

theorem
nonempty_pullback_fibreModule_tensor_sectionTwist_tensor_idealModule_iso_of_supportedIn_of_disjoint
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {r e : ℕ}
    (D : RelEffCartierDiv c e t) (hDU : D.SupportedIn U)
    {k : Type u} [Field k] (pt : Spec (CommRingCat.of k) ⟶ T)
    {Y : Scheme.{u}} (i₂ : Y ⟶ pullback (pullback.snd c t) pt)
    (hD : ∀ y : Y, (pullback.fst (pullback.snd c t) pt).base (i₂.base y) ∉ D.I.support)
    (hε : ∀ y : Y, (pullback.fst (pullback.snd c t) pt).base (i₂.base y) ∉
      Set.range (rigSection c t ε).base)
    (LL : (pullback c t).Modules)
    (hLL₂ : Nonempty ((Scheme.Modules.pullback i₂).obj (fibreModule c t pt LL) ≅
      (Scheme.Modules.pullback i₂).obj (SheafOfModules.unit (pullback (pullback.snd c t)
        pt).ringCatSheaf))) :
    Nonempty ((Scheme.Modules.pullback i₂).obj (fibreModule c t pt (LL ⊗ (sectionTwist c ε t r ⊗
      D.idealModule))) ≅
      (Scheme.Modules.pullback i₂).obj (SheafOfModules.unit (pullback (pullback.snd c t)
        pt).ringCatSheaf))  := by
  let σ := rigSection c t ε
  let q := pullback.snd c t
  have : IsClosedImmersion σ := by
    have sec : σ ≫ q = 𝟙 T := pullback.lift_snd _ _ _
    have : IsClosedImmersion (σ ≫ q) := sec.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 T))
    exact IsClosedImmersion.of_comp σ q
  let p := pullback.fst q pt
  have avoid : ∀ y : Y, (i₂ ≫ p).base y ∉ ((sectionIdeal c ε t).support : Set ↥(pullback c t)) := by
    unfold sectionIdeal
    rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosedMap.isClosed_range.closure_eq]
    exact hε
  obtain ⟨e⟩ := Scheme.Modules.twistOffSupport (i₂ ≫ p) (sectionIdeal c ε t) D.I
    (isInvertible_sectionIdeal_of_range_subset c ε U hεU t)
    (D.isInvertible_I_of_supportedIn U hDU) r avoid hD LL
  let a := Scheme.Modules.pullbackComp i₂ p
  exact hLL₂.map fun b => a.app _ ≪≫ e ≪≫ (a.app LL).symm ≪≫ b

end AlgebraicGeometry.RelPicard
