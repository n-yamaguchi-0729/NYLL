/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Nyll.AbelianVarieties.NeronModels.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.NoetherianSpace
public import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.SpanOverBaseSeparated
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.GluingDensity
public import Nyll.AbelianVarieties.NeronModels.QuasiFiniteGluing
public import Nyll.SchemeTheory.LocalGeometry.Normality
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover

/-!
# Separated models from translation charts

Glue two open charts, prove separation using their graph intersection, and retain dense
partial multiplication after gluing. The reduced graph and fibre-density calculus are shared
with the existing construction modules.
-/

@[expose] public section

section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (sA exists_lift_of_isClosedImmersion dense_fibre_jA translate)
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (jA jA_fst jA_snd isPullback_jA mem_of_dense_fibre)

universe u

namespace NeronModelInfra

section Overlap

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
  (a : Spec (.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

/-- Inserting a section commutes with forgetting the last coordinate.
The outer rectangle retains the last coordinate and is the product square. -/
private theorem insertForgetLast :
    IsPullback (sA y a ha) (pullback.fst y y) (firstSecondProjection y) (jA y a ha) := by
  have comm : sA y a ha ≫ firstSecondProjection y = pullback.fst y y ≫ jA y a ha := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, jA_fst, jA_snd,
        pullback.lift_fst, pullback.lift_snd, Category.comp_id]
  refine IsPullback.of_right ?_ comm
    (IsPullback.of_hasPullback (pullback.fst y y ≫ y) y).flip
  rw [pullback.lift_snd, ← Category.assoc, jA_fst, Category.assoc, ha, Category.comp_id]
  exact (IsPullback.of_hasPullback y y).flip

/-- Forgetting the middle coordinate gives the same outer square over
the first coordinate. Cancel the section square to recover this pullback. -/
private theorem insertForgetMiddle :
    IsPullback (sA y a ha) (pullback.snd y y) (firstThirdProjection y) (jA y a ha) := by
  have comm : sA y a ha ≫ firstThirdProjection y = pullback.snd y y ≫ jA y a ha := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
        Category.assoc, jA_fst]
      exact pullback.condition_assoc (f := y) (g := y) a
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Category.assoc, jA_snd, Category.comp_id]
  refine IsPullback.of_bot ?_ comm (isPullback_jA y a ha)
  rw [pullback.lift_fst, ← pullback.condition (f := y) (g := y)]
  exact (insertForgetLast y a ha).paste_vert (isPullback_jA y a ha)

/-- A relatively maximal point in the first chart lifts to the overlap,
hence belongs to the second chart as well. -/
private theorem crossChart [TopologicalSpace.NoetherianSpace Y]
    {Z G : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (i j : SchemeHomOver y z) [IsOpenImmersion i.val]
    (u v : G ⟶ Y) (comm : u ≫ i.val = v ≫ j.val)
    (dense : ∀ s, Dense ((Subtype.val : {t : Y // y t = s} → Y) ⁻¹' Set.range u))
    [IsOpenImmersion u] (x : Y)
    (maximal : ∀ q : Z, q ⤳ i.val x → z q = z (i.val x) → q = i.val x) :
    i.val x ∈ Set.range j.val := by
  have top : ∀ w : Y, w ⤳ x → y w = y x → w = x := by
    intro w h hw
    apply i.val.isOpenEmbedding.injective
    apply maximal _ (h.map i.val.continuous)
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, i.property, hw]
  obtain ⟨g, rfl⟩ := mem_of_dense_fibre y _ u.isOpenEmbedding.isOpen_range _ (dense _) x rfl top
  exact ⟨v g, congrArg (fun k : G ⟶ Z => k g) comm.symm⟩

/-- Both overlap projections are the base changes of projections of the
closed graph. The graph contains the original multiplication, so the two
given fibre density hypotheses suffice for both open charts. -/
private theorem overlapDensity [TopologicalSpace.NoetherianSpace Y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (domain : ∀ b, Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.fst y y q = b} →
      ↑(pullback y y)) ⁻¹' (U : Set ↑(pullback y y))))
    (image : ∀ b, Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.fst y y q = b} →
      ↑(pullback y y)) ⁻¹' Set.range (firstMultiplicationChart y U m)))
    {G : Scheme.{u}} (γ : G ⟶ tripleFiberProduct y)
    [IsOpenImmersion (γ ≫ firstSecondProjection y)]
    [IsOpenImmersion (γ ≫ firstThirdProjection y)]
    (inside : Set.range (multiplicationGraph y U m) ⊆ Set.range γ)
    {Z : Scheme.{u}} {z : Z ⟶ Spec (.of R)}
    (ι τ : SchemeHomOver y z) [IsOpenImmersion ι.val] [IsOpenImmersion τ.val]
    (cover : ∀ p, p ∈ Set.range ι.val ∨ p ∈ Set.range τ.val)
    (comm : (pullback.snd γ (sA y a ha) ≫ pullback.fst y y) ≫ τ.val =
      (pullback.snd γ (sA y a ha) ≫ pullback.snd y y) ≫ ι.val) :
    (∀ p, (∀ q, q ⤳ p → z q = z p → q = p) → p ∈ Set.range ι.val) ∧
    (∀ p, (∀ q, q ⤳ p → z q = z p → q = p) → p ∈ Set.range τ.val) := by
  have projection (r : tripleFiberProduct y ⟶ pullback y y) :
      Set.range (multiplicationGraph y U m ≫ r) ⊆ Set.range (γ ≫ r) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := inside ⟨x, rfl⟩
    exact ⟨g, congrArg (fun t => r t) hg⟩
  have h₁ := projection (firstSecondProjection y)
  have h₂ := projection (firstThirdProjection y)
  have pair : multiplicationGraph y U m ≫ firstThirdProjection y =
      firstMultiplicationChart y U m := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  rw [pullback.lift_fst, Scheme.Opens.range_ι] at h₁
  rw [pair] at h₂
  have sq₁ := (IsPullback.of_hasPullback γ (sA y a ha)).paste_vert (insertForgetLast y a ha)
  have sq₂ := (IsPullback.of_hasPullback γ (sA y a ha)).paste_vert (insertForgetMiddle y a ha)
  have : IsOpenImmersion (pullback.snd γ (sA y a ha) ≫ pullback.fst y y) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq₁ inferInstance
  have : IsOpenImmersion (pullback.snd γ (sA y a ha) ≫ pullback.snd y y) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq₂ inferInstance
  constructor
  · intro p hp
    rcases cover p with h | ⟨x, rfl⟩
    · exact h
    refine crossChart y τ ι _ _ comm ?_ x hp
    intro s
    rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback sq₁.flip]
    exact dense_fibre_jA y a ha _ s ((domain _).mono (Set.preimage_mono h₁))
  · intro p hp
    rcases cover p with ⟨x, rfl⟩ | h
    · refine crossChart y ι τ _ _ comm.symm ?_ x hp
      intro s
      rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback sq₂.flip]
      exact dense_fibre_jA y a ha _ s ((image _).mono (Set.preimage_mono h₂))
    · exact h

end Overlap

/-- Glue the two copies along the restricted graph using the separated
span construction. -/
theorem exists_isSeparated_isOpenImmersion_isPullback_glue_translate_of_isClosedImmersion_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y) [IsClosedImmersion γ]
    (hγ : Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
      U.ι m.val m.property.symm).base ⊆
      Set.range γ.base)
    [IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)]
    [IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc]; exact pullback.condition))]
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _) :
    ∃ (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R)) (ι τ : SchemeHomOver y y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.val ∧ IsOpenImmersion τ.val ∧
      (∀ p : Y', p ∈ Set.range ι.val.base ∨ p ∈ Set.range τ.val.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.val.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range τ.val.base) ∧
      IsPullback
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.fst y y)
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.snd y y)
        τ.val ι.val ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t y)
          (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
        w.val ≫ U.ι ≫ pullback.fst y y = t ≫ a → w.val ≫ U.ι ≫ pullback.snd y y = x.val →
        x.val ≫ τ.val = w.val ≫ m.val ≫ ι.val) := by
  let c := pullback.snd γ (sA y a ha)
  let l := c ≫ pullback.fst y y
  let r := c ≫ pullback.snd y y
  have : IsOpenImmersion l := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    ((IsPullback.of_hasPullback γ (sA y a ha)).paste_vert (insertForgetLast y a ha)) inferInstance
  have : IsOpenImmersion r := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    ((IsPullback.of_hasPullback γ (sA y a ha)).paste_vert (insertForgetMiddle y a ha)) inferInstance
  have w : l ≫ y = r ≫ y := by simp only [l, r, Category.assoc, pullback.condition]
  let z := SpanGlue.desc l r y y w
  let τ : SchemeHomOver y z := ⟨SpanGlue.ι₁ l r, SpanGlue.ι₁_desc l r y y w⟩
  let ι : SchemeHomOver y z := ⟨SpanGlue.ι₂ l r, SpanGlue.ι₂_desc l r y y w⟩
  have : IsOpenImmersion τ.val := SpanGlue.isOpenImmersion_ι₁ l r
  have : IsOpenImmersion ι.val := SpanGlue.isOpenImmersion_ι₂ l r
  have cov : ∀ p, p ∈ Set.range ι.val ∨ p ∈ Set.range τ.val :=
    fun p => (SpanGlue.ι_jointly_surjective l r p).symm
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : IsNoetherian Y := {}
  have : CompactSpace (SpanGlue.glued l r) := SpanGlue.compactSpace_glued l r
  have glue : l ≫ τ.val = r ≫ ι.val := SpanGlue.glue_condition l r
  obtain ⟨dι, dτ⟩ := overlapDensity y a ha U m hU₁ hΦ₁ γ hγ ι τ cov glue
  refine ⟨_, z, ι, τ, ?_, SpanGlue.isSeparated_desc l r y y w ?_,
    SpanGlue.locallyOfFiniteType_desc l r y y w, quasiCompact_of_compactSpace z,
    inferInstance, inferInstance, cov, dι, dτ, SpanGlue.isPullback_ι l r, ?_⟩
  · have : IsZariskiLocalAtSource @Smooth.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (SpanGlue.chartCover l r)
    rintro (_ | _)
    · change Smooth (τ.val ≫ z)
      rw [τ.property]
      infer_instance
    · change Smooth (ι.val ≫ z)
      rw [ι.property]
      infer_instance
  · have eq : pullback.lift l r w = c := by
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
    rw [eq]
    exact inferInstanceAs (IsClosedImmersion (pullback.snd γ (sA y a ha)))
  · have : IsReduced (U : Scheme.{u}) :=
      isReduced_of_smooth_of_isReduced (U.ι ≫ pullback.fst y y ≫ y)
    obtain ⟨b, hb⟩ := exists_lift_of_isClosedImmersion (multiplicationGraph y U m) γ hγ
    have agreement : c ≫ pullback.fst y y ≫ τ.val = c ≫ pullback.snd y y ≫ ι.val := by
      rw [← Category.assoc, ← Category.assoc]
      exact glue
    intro T t x u
    exact translate y U m a ha γ b hb ι τ agreement t x.val x.property u.val

open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure
  (dense_of_forall_dense_fibre Gc γc range_γc denseRange_g0 exists_comp_γc_eq)
open scoped AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts
  (dense_fibre_image_of_homeomorph)

/-- All three projections use the same criterion. Field-valued injectivity
gives universal injectivity, and the original graph gives a dense section
on the open image of the corresponding chart. -/
private theorem graphProjection
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (b : (U : Scheme.{u}) ⟶ Gc y U m) (hb : b ≫ γc y U m = multiplicationGraph y U m)
    (q : tripleFiberProduct y ⟶ pullback y y)
    (base : q ≫ pullback.fst y y ≫ y = firstSecondProjection y ≫ pullback.fst y y ≫ y)
    (chart : (U : Scheme.{u}) ⟶ pullback y y) [IsOpenImmersion chart]
    (eq : multiplicationGraph y U m ≫ q = chart)
    (dense : Dense (Set.range chart))
    (inj : ∀ (K : Type u) [Field K],
      Function.Injective (fun g : Spec (.of K) ⟶ Gc y U m => g ≫ γc y U m ≫ q)) :
    IsOpenImmersion (γc y U m ≫ q) ∧ Set.range chart ⊆ Set.range (γc y U m ≫ q) := by
  let p := γc y U m ≫ q
  have factor : b ≫ p = chart := by
    dsimp only [p]
    rw [← Category.assoc, hb, eq]
  refine ⟨?_, ?_⟩
  · have : UniversallyInjective p := ((tfae_universallyInjective p).out 1 2).mpr inj
    have : IsSeparated (q ≫ pullback.fst y y ≫ y) := by rw [base]; infer_instance
    have : QuasiCompact (q ≫ pullback.fst y y ≫ y) := by rw [base]; infer_instance
    have : LocallyOfFiniteType (q ≫ pullback.fst y y ≫ y) := by rw [base]; infer_instance
    have : IsSeparated q := IsSeparated.of_comp q (pullback.fst y y ≫ y)
    have : QuasiCompact q := QuasiCompact.of_comp q (pullback.fst y y ≫ y)
    have : LocallyOfFiniteType q := locallyOfFiniteType_of_comp q (pullback.fst y y ≫ y)
    have : LocallyQuasiFinite p := LocallyQuasiFinite.of_injective p.injective
    have : IsLocallyNoetherian (pullback y y) :=
      LocallyOfFiniteType.isLocallyNoetherian (pullback.fst y y ≫ y)
    refine isOpenImmersion_of_locallyQuasiFinite_of_isIntegrallyClosed_stalk_of_denseRange p
      (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
        (pullback.fst y y ≫ y)) chart.opensRange dense (chart.isoOpensRange.inv ≫ b) ?_ ?_
    · rw [Category.assoc, factor, Scheme.Hom.isoOpensRange_inv_comp]
    · exact (denseRange_g0 b hb).comp
        (Scheme.homeoOfIso chart.isoOpensRange.symm).surjective.denseRange b.continuous
  · rw [← factor]
    rintro _ ⟨x, rfl⟩
    exact ⟨b x, rfl⟩

/-- Close the graph once, then apply the projection criterion to each
ordered pair of coordinates. -/
theorem exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
        (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
        (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val ((Category.assoc _ _ _).trans
        m.property.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
        Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
          ((Category.assoc _ _ _).trans m.property.symm)).base))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
        Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
          ((Category.assoc _ _ _).trans m.property.symm)).base))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
        (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
        Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
          (m.property.trans (by rw [Category.assoc, pullback.condition]))).base))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
        Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
          (m.property.trans (by rw [Category.assoc, pullback.condition]))).base))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val →
      p.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
      q.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val) :
    ∃ (G : Scheme.{u}) (γ : G ⟶ pullback (pullback.fst y y ≫ y) y),
      IsClosedImmersion γ ∧ IsReduced G ∧
      Set.range γ.base =
        closure (Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.val
          m.property.symm).base) ∧
      IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y) ∧
      IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc]; exact pullback.condition)) ∧
      IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition))
          ∧
      (∀ x : Y,
        Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
          y)) ⁻¹'
          Set.range (γ ≫ pullback.fst (pullback.fst y y ≫ y) y).base) ∧
        Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
          y)) ⁻¹'
          Set.range (γ ≫ pullback.fst (pullback.fst y y ≫ y) y).base) ∧
        Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
          y)) ⁻¹'
          Set.range (γ ≫ pullback.lift (f := y) (g := y)
            (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y
              y ≫ y) y)
            (by rw [Category.assoc]; exact pullback.condition)).base) ∧
        Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
          y)) ⁻¹'
          Set.range (γ ≫ pullback.lift (f := y) (g := y)
            (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y
              y ≫ y) y)
            (by rw [Category.assoc]; exact pullback.condition)).base) ∧
        Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
          y)) ⁻¹'
          Set.range (γ ≫ pullback.lift (f := y) (g := y)
            (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y
              y ≫ y) y)
            (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact
              pullback.condition)).base) ∧
        Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
          y)) ⁻¹'
          Set.range (γ ≫ pullback.lift (f := y) (g := y)
            (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y
              y ≫ y) y)
            (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact
              pullback.condition)).base)) := by
  have : IsOpenImmersion (firstMultiplicationChart y U m) := hΦ
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  have : IsReduced (U : Scheme.{u}) :=
    isReduced_of_smooth_of_isReduced (U.ι ≫ pullback.fst y y ≫ y)
  let γ := γc y U m
  obtain ⟨b, hb⟩ := exists_comp_γc_eq y U m (multiplicationGraph y U m) subset_closure
  have inside {K : Type u} [Field K] (g : Spec (.of K) ⟶ Gc y U m) :
      Set.range (g ≫ γ) ⊆ closure (Set.range (multiplicationGraph y U m)) := by
    rw [← range_γc]
    rintro _ ⟨x, rfl⟩
    exact ⟨g x, rfl⟩
  have rigid {K : Type u} [Field K] (g h : Spec (.of K) ⟶ Gc y U m) :=
    eq_of_comp_eq_of_range_subset_closure_range_lift_of_forall_dense_preimage_fibre
      y U m hU₁ hΦ hΨ hassoc (g ≫ γ) (h ≫ γ) (inside g) (inside h)
  let swap := Scheme.homeoOfIso (pullbackSymmetry y y)
  let ψ := secondMultiplicationChart y U m ≫ (pullbackSymmetry y y).hom
  have swapRange : Set.range ψ = swap '' Set.range (secondMultiplicationChart y U m) :=
    Set.range_comp (pullbackSymmetry y y).hom.base (secondMultiplicationChart y U m).base
  have flip₁ (x : Y) :
      Dense ((Subtype.val : {w : ↑(pullback y y) // pullback.fst y y w = x} →
        ↑(pullback y y)) ⁻¹' Set.range ψ) := by
    rw [swapRange]
    refine dense_fibre_image_of_homeomorph swap (pullback.fst y y) (pullback.snd y y)
      ?_ x (hΨ₂ x)
    intro w
    exact congrArg (fun f : pullback y y ⟶ Y => f w) (pullbackSymmetry_hom_comp_fst y y)
  have flip₂ (x : Y) :
      Dense ((Subtype.val : {w : ↑(pullback y y) // pullback.snd y y w = x} →
        ↑(pullback y y)) ⁻¹' Set.range ψ) := by
    rw [swapRange]
    refine dense_fibre_image_of_homeomorph swap (pullback.snd y y) (pullback.fst y y)
      ?_ x (hΨ₁ x)
    intro w
    exact congrArg (fun f : pullback y y ⟶ Y => f w) (pullbackSymmetry_hom_comp_snd y y)
  have base₁₃ : firstThirdProjection y ≫ pullback.fst y y ≫ y =
      firstSecondProjection y ≫ pullback.fst y y ≫ y := by
    rw [pullback.lift_fst_assoc, Category.assoc]
  have base₂₃ : secondThirdProjection y ≫ pullback.fst y y ≫ y =
      firstSecondProjection y ≫ pullback.fst y y ≫ y := by
    rw [pullback.lift_fst_assoc, Category.assoc, ← pullback.condition]
  have graph₁₃ : multiplicationGraph y U m ≫ firstThirdProjection y =
      firstMultiplicationChart y U m := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc]
  have graph₂₃ : multiplicationGraph y U m ≫ secondThirdProjection y = ψ := by
    apply pullback.hom_ext <;>
      simp only [ψ, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd]
  have dU : Dense (Set.range U.ι) := by
    rw [Scheme.Opens.range_ι]
    exact dense_of_forall_dense_fibre (pullback.fst y y) _ hU₁
  obtain ⟨o₁₂, r₁₂⟩ := graphProjection y U m b hb (firstSecondProjection y) rfl
    U.ι (pullback.lift_fst _ _ _) dU
    (fun _ _ g h e => (cancel_mono γ).mp ((rigid g h).1
      (by simpa only [Category.assoc] using e)))
  obtain ⟨o₁₃, r₁₃⟩ := graphProjection y U m b hb (firstThirdProjection y) base₁₃
    (firstMultiplicationChart y U m) graph₁₃ (dense_of_forall_dense_fibre (pullback.fst y y) _ hΦ₁)
    (fun _ _ g h e => (cancel_mono γ).mp ((rigid g h).2.1
      (by simpa only [Category.assoc] using e)))
  obtain ⟨o₂₃, r₂₃⟩ := graphProjection y U m b hb (secondThirdProjection y) base₂₃
    ψ graph₂₃ (dense_of_forall_dense_fibre (pullback.fst y y) _ flip₁)
    (fun _ _ g h e => (cancel_mono γ).mp ((rigid g h).2.2
      (by simpa only [Category.assoc] using e)))
  rw [Scheme.Opens.range_ι] at r₁₂
  exact ⟨Gc y U m, γ, inferInstance, inferInstance, range_γc y U m, o₁₂, o₁₃, o₂₃, fun x =>
    ⟨(hU₁ x).mono (Set.preimage_mono r₁₂), (hU₂ x).mono (Set.preimage_mono r₁₂),
      (hΦ₁ x).mono (Set.preimage_mono r₁₃), (hΦ₂ x).mono (Set.preimage_mono r₁₃),
      (flip₁ x).mono (Set.preimage_mono r₂₃), (flip₂ x).mono (Set.preimage_mono r₂₃)⟩⟩

/-- Extend the partial law to the two-chart cover. The same overlap
calculation applies to any prescribed gluing square. -/
theorem exists_opens_forall_dense_preimage_fibre_of_isPullback_glue_translate_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hassoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
        (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val →
      p.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
      q.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)
    {G : Scheme.{u}} (γ : G ⟶ pullback (pullback.fst y y ≫ y) y) [IsClosedImmersion γ]
    (hΓ : Set.range γ.base =
      closure (Set.range (pullback.lift (f := pullback.fst y y ≫ y) (g := y) U.ι m.val
        m.property.symm).base))
    [IsOpenImmersion (γ ≫ pullback.fst (pullback.fst y y ≫ y) y)]
    [IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.fst y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc]; exact pullback.condition))]
    [IsOpenImmersion (γ ≫ pullback.lift (f := y) (g := y)
        (pullback.fst (pullback.fst y y ≫ y) y ≫ pullback.snd y y) (pullback.snd (pullback.fst y y ≫
          y) y)
        (by rw [Category.assoc, ← pullback.condition (f := y) (g := y)]; exact pullback.condition))]
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R))
    [Smooth y'] [IsSeparated y'] [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι τ : SchemeHomOver y y') [IsOpenImmersion ι.val] [IsOpenImmersion τ.val]
    (hcov : ∀ p : Y', p ∈ Set.range ι.val.base ∨ p ∈ Set.range τ.val.base)
    (hΓa : IsPullback
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.fst y y)
        (pullback.snd γ
            (pullback.lift (f := pullback.fst y y ≫ y) (g := y)
              (pullback.lift (f := y) (g := y) (pullback.fst y y ≫ y ≫ a) (pullback.fst y y)
                (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]))
              (pullback.snd y y)
              (by rw [pullback.lift_fst_assoc, Category.assoc, Category.assoc, ha, Category.comp_id,
                pullback.condition])) ≫ pullback.snd y y)
        τ.val ι.val) :
    ∃ (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'),
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (U' : Set ↑(pullback y' y')))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
            ((Category.assoc _ _ _).trans m'.property.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
        ↑(pullback y' y')) ⁻¹'
          (Set.range (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
            (m'.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
        u.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ U'.ι ≫ pullback.fst y' y' →
        p.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ m'.val →
        p.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ U'.ι ≫ pullback.snd y' y' →
        q.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ U'.ι ≫ pullback.fst y' y' →
        q.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ m'.val →
        p.val ≫ m'.val = q.val ≫ m'.val) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫ pullback.fst
        y y ≫ y)),
        ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.val ≫ U'.ι ≫ pullback.fst y' y' = w.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
          w'.val ≫ U'.ι ≫ pullback.snd y' y' = w.val ≫ U.ι ≫ pullback.snd y y ≫ ι.val ∧
          w'.val ≫ m'.val = w.val ≫ m.val ≫ ι.val) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : IsNoetherian Y := {}
  have hgr : Set.range (multiplicationGraph y U m) ⊆ Set.range γ := by
    rw [hΓ]
    exact subset_closure
  obtain ⟨hιd, hτd⟩ := overlapDensity y a ha U m hU₁ hΦ₁ γ hgr ι τ hcov hΓa.w
  obtain ⟨U', m', hqΦ, hqΨ, hext, hp1, hp2⟩ :=
    exists_opens_locallyQuasiFinite_forall_exists_comp_eq_of_glue_translate_of_section
      y U m hU₁ hΦ hΨ hassoc γ hΓ a ha y' ι τ hιd hΓa.w
  have : LocallyQuasiFinite (firstMultiplicationChart y' U' m') := hqΦ
  have : LocallyQuasiFinite (secondMultiplicationChart y' U' m') := hqΨ
  obtain ⟨hΦ', hΨ', hassoc'⟩ :=
    isOpenImmersion_lift_and_forall_comp_eq_of_locallyQuasiFinite_of_forall_exists_comp_eq
      y U m hU₁ hΦ hΦ₁ hΨ hΨ₁ hassoc y' ι hιd U' m' hext
  obtain ⟨d₁, d₂, d₃, d₄, d₅, d₆⟩ :=
    NeronModelInfra.forall_dense_preimage_fibre_of_forall_exists_comp_eq_glue_translate
      y U m hU₁ hU₂ hΦ₁ hΦ₂ hΨ hΨ₁ hΨ₂ a ha y' ι τ hcov hιd hτd U' m' hext hp1 hp2
  exact ⟨U', m', d₁, d₂, hΦ', d₃, d₄, hΨ', d₅, d₆, hassoc', hext⟩

end NeronModelInfra

end
end
