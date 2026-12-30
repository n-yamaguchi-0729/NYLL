/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.Basic
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sets.Opens
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Tactic.Algebraize
public import Mathlib.Tactic.Push
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.SectionVanishingClosedSubscheme

/-! # Descent of fibrewise support inclusions -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

open Scheme.Modules in
theorem descendZeroSupport {X Y : Scheme.{u}} (π : Y ⟶ X) [Flat π] [Surjective π]
    {M : X.Modules} (line : Scheme.Modules.IsInvertible M) {N : Y.Modules}
    (i : (Scheme.Modules.pullback π).obj M ≅ N) (U : Set X)
    (test : ∀ t : 𝟙_ Y.Modules ⟶ N, t ≠ 0 → ((zeroSchemeIdeal t).support : Set Y) ⊆ π ⁻¹' U)
    (s : 𝟙_ X.Modules ⟶ M) (nz : s ≠ 0) :
    ((zeroSchemeIdeal s).support : Set X) ⊆ U := by
  let t := pullbackUnitHom π s ≫ i.hom
  have ideal : zeroSchemeIdeal t = (zeroSchemeIdeal s).comap π :=
    (zeroSchemeIdeal_comp_eq_of_isIso _ i.hom).trans (line.comap_zeroSchemeIdeal π s).symm
  have nonzero : t ≠ 0 := by
    intro vanish
    apply nz
    apply (line.zeroSchemeIdeal_eq_bot_iff s).mp
    apply le_bot_iff.mp
    apply (Scheme.IdealSheafData.comap_le_comap_iff_of_flat_surjective π _ _).mp
    rw [← ideal, vanish, zeroSchemeIdeal_zero]
    exact bot_le
  have bound := test t nonzero
  rw [ideal, Scheme.IdealSheafData.support_comap] at bound
  intro x hx
  obtain ⟨y, rfl⟩ := π.surjective x
  exact bound (show y ∈ ((zeroSchemeIdeal s).support.preimage π.continuous : Set Y) from hx)

theorem support_zeroSchemeIdeal_fibre_subset_of_support_zeroSchemeIdeal_fibre_subset_extension
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) (U : C.Opens)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (M : (pullback c t).Modules)
    (hM : Scheme.Modules.IsInvertible M)
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (K : Type u) [Field K] [Algebra k K]
    (hK : ∀ τ : 𝟙_ (pullback c ((Scheme.TwoAffineOpenCover.specMap k K ≫ s) ≫ t)).Modules ⟶
        (Scheme.Modules.pullback (mapOnProdOver c (Scheme.TwoAffineOpenCover.specMap k K ≫ s)
          rfl)).obj M,
      τ ≠ 0 →
        ((Scheme.Modules.zeroSchemeIdeal τ).support : Set ↥(pullback c
          ((Scheme.TwoAffineOpenCover.specMap k K ≫ s) ≫ t))) ⊆
          ((pullback.fst c ((Scheme.TwoAffineOpenCover.specMap k K ≫ s) ≫ t)) ⁻¹ᵁ U :
            Set ↥(pullback c ((Scheme.TwoAffineOpenCover.specMap k K ≫ s) ≫ t)))) :
    ∀ τ : 𝟙_ (pullback c (s ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c s rfl)).obj M,
      τ ≠ 0 →
        ((Scheme.Modules.zeroSchemeIdeal τ).support : Set ↥(pullback c (s ≫ t))) ⊆
          ((pullback.fst c (s ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (s ≫ t))) := by
  let b := Scheme.TwoAffineOpenCover.specMap k K
  have : Flat b := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField k) _
  have : Subsingleton ↥(Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Nonempty ↥(Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have : Surjective b := inferInstance
  let w := (Category.assoc b s t).symm
  let π := mapOnProdOver c b w
  have cart := (isPullback_mapOnProdOver c b w).flip
  have : Flat π := MorphismProperty.of_isPullback cart inferInstance
  have : Surjective π := MorphismProperty.of_isPullback cart inferInstance
  have eq : π ≫ mapOnProdOver c s rfl = mapOnProdOver c (b ≫ s) rfl := by
    apply pullback.hom_ext <;>
      simp only [π, Category.assoc, mapOnProdOver_fst, mapOnProdOver_snd, mapOnProdOver_snd_assoc]
  let i := (Scheme.Modules.pullbackComp π (mapOnProdOver c s rfl)).app M ≪≫
    (Scheme.Modules.pullbackCongr eq).app M
  refine descendZeroSupport π (hM.pullback (mapOnProdOver c s rfl)) i
    ((pullback.fst c (s ≫ t)) ⁻¹ᵁ U : Set _) ?_
  intro τ nz y hy
  change pullback.fst c (s ≫ t) (π y) ∈ U
  rw [← Scheme.Hom.comp_apply, show π ≫ pullback.fst c (s ≫ t) = _ from mapOnProdOver_fst c b w]
  exact hK τ nz hy

end AlgebraicGeometry.RelPicard
