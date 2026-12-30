/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.NeronModels.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Nyll.AbelianVarieties.NeronModels.DenseOpens
public import Nyll.AbelianVarieties.NeronModels.SeparatedGluing
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.QuasiFiniteGluing
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-!
# Extending partial multiplication on a smooth model

Fiberwise dense domains extend multiplication and its translations. Associativity then
constructs a relative group law, while graph closure controls enlargements of the domain.
-/

@[expose] public section

namespace AbelianVarieties.NOSProofs.MultiplicationExtension.Extension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology NeronModelInfra
open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity

universe u

/-- A generic point of one component of its fibre. -/
def FibMax {X B : Scheme.{u}} (f : X ⟶ B) (x : X) : Prop :=
  ∀ z : X, z ⤳ x → f z = f x → z = x

theorem exists_fibMax {X B : Scheme.{u}} (f : X ⟶ B) (t : B) (ht : t ∈ Set.range f.base) :
    ∃ x : X, f x = t ∧ FibMax f x := by
  obtain ⟨a, rfl⟩ := ht
  obtain ⟨x, hx, -, maximal⟩ := DenseSliceLocus.exists_fibre_maximal f a
  exact ⟨x, hx, fun z h e => maximal z (e.trans hx) h⟩

/-- A relative generic point can equivalently be tested in the
scheme-theoretic fibre. -/
private theorem genericAt {X B : Scheme.{u}} (f : X ⟶ B) {t : B} (w : f.fiber t) :
    FibMax f (f.fiberι t w) ↔ ∀ v : f.fiber t, v ⤳ w → v = w := by
  have hbase (v : f.fiber t) : f (f.fiberι t v) = t := (f.fiberHomeo t v).property
  constructor
  · intro h v hv
    exact (f.fiberι t).isEmbedding.injective
      (h _ (hv.map (f.fiberι t).continuous) ((hbase v).trans (hbase w).symm))
  · intro h z hz he
    obtain ⟨v, rfl⟩ : z ∈ Set.range (f.fiberι t) := by
      rw [f.range_fiberι]
      exact he.trans (hbase w)
    exact congrArg (f.fiberι t) (h v ((f.fiberι t).isEmbedding.isInducing.specializes_iff.mp hz))

theorem fibMax_fst_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst snd f g) {ω : P} (hω : FibMax snd ω) :
    FibMax f (fst ω) := by
  let t := snd ω
  obtain ⟨u, flat, hu⟩ : ∃ u : snd.fiber t ⟶ f.fiber (g t), Flat u ∧
      u ≫ f.fiberι (g t) = snd.fiberι t ≫ fst := by
    have : Subsingleton ↥(Spec (Z.residueField (g t))) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum (Z.residueField (g t))))
    exact ⟨_, MorphismProperty.of_isPullback (P := @Flat)
      (isPullback_fiberToSpecResidueField_of_isPullback h t).flip inferInstance,
      pullback.lift_fst _ _ _⟩
  let w := snd.asFiber ω
  have hw : snd.fiberι t w = ω := snd.fiberι_asFiber ω
  have image : f.fiberι (g t) (u w) = fst ω := by
    rw [← Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply, hw]
  rw [← image, genericAt]
  intro v hv
  obtain ⟨v', hv', rfl⟩ := Flat.generalizingMap u hv
  exact congrArg u ((genericAt snd w).mp (by rw [hw]; exact hω) v' hv')

theorem transfer {X P Y : Scheme.{u}} {p : P ⟶ Y}
    (i j : X ⟶ P) [IsOpenImmersion i] [IsOpenImmersion j] (eq : i ≫ p = j ≫ p)
    {x : X} (h : FibMax p (i x)) : FibMax p (j x) := by
  intro z hz he
  obtain ⟨w, rfl⟩ := hz.mem_open j.isOpenEmbedding.isOpen_range ⟨x, rfl⟩
  apply congrArg j
  apply i.isOpenEmbedding.injective
  apply h _ ((j.isOpenEmbedding.isInducing.specializes_iff.mp hz).map i.continuous)
  change (i ≫ p) w = (i ≫ p) x
  rw [eq]
  exact he

/-- Insert a free middle variable between two given coordinates. Both
windows can be imposed at once since each is dense in every relevant
fibre. The pointwise condition records how generic middle variables
project onto the two windows. -/
theorem middle {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] [Surjective y]
    {X : Scheme.{u}} (A B : X ⟶ pullback y y) [IsOpenImmersion A] [IsOpenImmersion B]
    (left : ∀ x : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.fst y y q = x} → _)
      ⁻¹' Set.range A))
    (right : ∀ x : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.snd y y q = x} → _)
      ⁻¹' Set.range B)) :
    ∃ (T : Scheme.{u}) (p : T ⟶ pullback y y) (u v : T ⟶ X),
      Smooth p ∧ Surjective p ∧
      p ≫ pullback.fst y y = u ≫ A ≫ pullback.fst y y ∧
      p ≫ pullback.snd y y = v ≫ B ≫ pullback.snd y y ∧
      u ≫ A ≫ pullback.snd y y = v ≫ B ≫ pullback.fst y y ∧
      ∀ t : T, FibMax p t →
        FibMax (pullback.fst y y) (A (u t)) ∧ FibMax (pullback.snd y y) (B (v t)) := by
  let l := pullback.fst y y
  let r := pullback.snd y y
  let a := pullback.fst r l
  let b := pullback.snd r l
  have eq : a ≫ r = b ≫ l := pullback.condition
  have base : l ≫ y = r ≫ y := pullback.condition
  let π := pullback.lift (f := y) (g := y) (a ≫ l) (b ≫ r)
    (by rw [Category.assoc, Category.assoc, base, reassoc_of% eq, base])
  have fst : π ≫ l = a ≫ l := pullback.lift_fst _ _ _
  have snd : π ≫ r = b ≫ r := pullback.lift_snd _ _ _
  have sa : IsPullback a π l l := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ fst (IsPullback.of_hasPullback y y).flip
    rw [snd, base]
    exact (IsPullback.of_hasPullback r l).flip.paste_horiz (IsPullback.of_hasPullback y y).flip
  have sb : IsPullback b π r r := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ snd (IsPullback.of_hasPullback y y)
    rw [fst, ← base]
    exact (IsPullback.of_hasPullback r l).paste_horiz (IsPullback.of_hasPullback y y)
  have : Smooth π := MorphismProperty.of_isPullback (P := @Smooth) sa inferInstance
  have : Surjective π := MorphismProperty.of_isPullback (P := @Surjective) sa inferInstance
  let W := (a ⁻¹ᵁ A.opensRange) ⊓ (b ⁻¹ᵁ B.opensRange)
  have covers : Surjective (W.ι ≫ π) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨w, hw⟩ := π.surjective z
    have : Nonempty {q : ↑(pullback r l) // π q = z} := ⟨⟨w, hw⟩⟩
    have da := dense_fibre_of_isPullback l π a l sa z _ (left (l z))
    have db := dense_fibre_of_isPullback r π b r sb z _ (right (r z))
    obtain ⟨q, hq⟩ := (da.inter_of_isOpen_left db
      ((A.isOpenEmbedding.isOpen_range.preimage a.continuous).preimage
        continuous_subtypeVal)).nonempty
    exact ⟨⟨q.val, hq⟩, q.property⟩
  have ha : Set.range (W.ι ≫ a) ⊆ Set.range A := by
    rintro _ ⟨x, rfl⟩
    exact x.property.1
  have hb : Set.range (W.ι ≫ b) ⊆ Set.range B := by
    rintro _ ⟨x, rfl⟩
    exact x.property.2
  let u := IsOpenImmersion.lift A (W.ι ≫ a) ha
  let v := IsOpenImmersion.lift B (W.ι ≫ b) hb
  have ua : u ≫ A = W.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have vb : v ≫ B = W.ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  refine ⟨_, W.ι ≫ π, u, v, inferInstance, covers, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, fst, reassoc_of% ua]
  · rw [Category.assoc, snd, reassoc_of% vb]
  · rw [reassoc_of% ua, reassoc_of% vb, eq]
  · intro t ht
    have mx : FibMax π (W.ι t) := by
      intro z hz he
      obtain ⟨z', rfl⟩ := hz.mem_open W.ι.isOpenEmbedding.isOpen_range ⟨t, rfl⟩
      exact congrArg W.ι (ht z' (W.ι.isOpenEmbedding.isInducing.specializes_iff.mp hz) he)
    rw [← Scheme.Hom.comp_apply, ua, ← Scheme.Hom.comp_apply v B, vb]
    exact ⟨fibMax_fst_of_isPullback sa mx, fibMax_fst_of_isPullback sb mx⟩

end AbelianVarieties.NOSProofs.MultiplicationExtension.Extension

section

namespace NeronModelInfra

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.MultiplicationExtension.Extension
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (exists_lift_of_isClosedImmersion)

section

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

/-- Associativity already forces all four maps to have the same base. -/
private theorem forgetBase
    (assoc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R))
      (u v p q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.fst y y →
      p.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val →
      p.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ U.ι ≫ pullback.snd y y →
      q.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ U.ι ≫ pullback.fst y y →
      q.val ≫ U.ι ≫ pullback.snd y y = v.val ≫ m.val →
      p.val ≫ m.val = q.val ≫ m.val)
    {T : Scheme.{u}} (u v p q : T ⟶ U)
    (mid : u ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.fst y y)
    (pl : p ≫ U.ι ≫ pullback.fst y y = u ≫ m.val)
    (pr : p ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.snd y y)
    (ql : q ≫ U.ι ≫ pullback.fst y y = u ≫ U.ι ≫ pullback.fst y y)
    (qr : q ≫ U.ι ≫ pullback.snd y y = v ≫ m.val) :
    p ≫ m.val = q ≫ m.val :=
  assoc (u ≫ U.ι ≫ pullback.fst y y ≫ y) ⟨u, rfl⟩
    ⟨v, by rw [← reassoc_of% mid, ← pullback.condition]⟩
    ⟨p, by rw [reassoc_of% pl, m.property]⟩ ⟨q, by rw [reassoc_of% ql]⟩ mid pl pr ql qr

/-- Cover the input plane by choices of b in (a,b) and (b,c).
On this cover multiply (a,b) first and then multiply by c. -/
private theorem productCover [Smooth y] [Surjective y]
    [IsOpenImmersion (firstMultiplicationChart y U m)]
    [IsOpenImmersion (secondMultiplicationChart y U m)]
    (ha : ∀ x : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.fst y y q = x} → _)
      ⁻¹' (U : Set ↑(pullback y y))))
    (hb : ∀ x : Y, Dense ((Subtype.val : {q : ↑(pullback y y) // pullback.snd y y q = x} → _)
      ⁻¹' Set.range (firstMultiplicationChart y U m)))
    (square : ∀ q : ↑(pullback y y), FibMax y (pullback.fst y y q) →
      FibMax y (pullback.snd y y q) → q ∈ U) :
    ∃ (T : Scheme.{u}) (p : T ⟶ pullback y y) (u v w : T ⟶ U),
      Smooth p ∧ Surjective p ∧
      p ≫ pullback.fst y y = u ≫ U.ι ≫ pullback.fst y y ∧
      p ≫ pullback.snd y y = v ≫ m.val ∧
      u ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.fst y y ∧
      w ≫ U.ι ≫ pullback.fst y y = u ≫ m.val ∧
      w ≫ U.ι ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.snd y y := by
  let A := firstMultiplicationChart y U m
  let B := secondMultiplicationChart y U m
  have af : A ≫ pullback.fst y y = U.ι ≫ pullback.fst y y := pullback.lift_fst _ _ _
  have asnd : A ≫ pullback.snd y y = m.val := pullback.lift_snd _ _ _
  have bf : B ≫ pullback.fst y y = m.val := pullback.lift_fst _ _ _
  have bs : B ≫ pullback.snd y y = U.ι ≫ pullback.snd y y := pullback.lift_snd _ _ _
  obtain ⟨T, p, u, v, sm, surj, left, right, mid, top⟩ :=
    middle y U.ι A (by rw [Scheme.Opens.range_ι]; exact ha) hb
  rw [asnd] at right
  rw [af] at mid
  let r := pullback.lift (f := y) (g := y) (u ≫ m.val) (v ≫ U.ι ≫ pullback.snd y y)
    (by
      have hbase := congrArg (· ≫ y) mid
      simpa only [Category.assoc, m.property, pullback.condition (f := y) (g := y)] using hbase)
  have rf : r ≫ pullback.fst y y = u ≫ m.val := pullback.lift_fst _ _ _
  have rs : r ≫ pullback.snd y y = v ≫ U.ι ≫ pullback.snd y y := pullback.lift_snd _ _ _
  let W := r ⁻¹ᵁ U
  have cover : Surjective (W.ι ≫ p) := by
    refine ⟨fun q => ?_⟩
    obtain ⟨t, ht, mx⟩ := exists_fibMax p q (p.surjective q)
    obtain ⟨h, k⟩ := top t mx
    have first : FibMax (pullback.fst y y) (A (u t)) :=
      transfer U.ι A af.symm h
    have second : FibMax (pullback.fst y y) (B (v t)) := by
      have pre : FibMax m.val (v t) := by
        intro z hz he
        apply A.isOpenEmbedding.injective
        apply k _ (hz.map A.continuous)
        change (A ≫ pullback.snd y y) z = (A ≫ pullback.snd y y) (v t)
        rw [asnd]
        exact he
      intro z hz he
      obtain ⟨w, rfl⟩ := hz.mem_open B.isOpenEmbedding.isOpen_range ⟨v t, rfl⟩
      apply congrArg B
      apply pre _ (B.isOpenEmbedding.isInducing.specializes_iff.mp hz)
      rw [← bf]
      exact he
    have good : t ∈ W := by
      apply square (r t)
      · have gen := fibMax_fst_of_isPullback (IsPullback.of_hasPullback y y).flip first
        change FibMax y ((r ≫ pullback.fst y y) t)
        rw [rf, ← asnd]
        exact gen
      · have gen := fibMax_fst_of_isPullback (IsPullback.of_hasPullback y y).flip second
        change FibMax y ((r ≫ pullback.snd y y) t)
        rw [rs, ← bs]
        exact gen
    exact ⟨⟨t, good⟩, ht⟩
  refine ⟨_, W.ι ≫ p, W.ι ≫ u, W.ι ≫ v, r.resLE U W le_rfl, inferInstance, cover,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, left, Category.assoc]
  · rw [Category.assoc, right, Category.assoc]
  · rw [Category.assoc, mid, Category.assoc]
  · rw [Scheme.Hom.resLE_comp_ι_assoc, rf, Category.assoc]
  · rw [Scheme.Hom.resLE_comp_ι_assoc, rs, Category.assoc]

end

open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement (DenseAlong)

theorem
    exists_mul_extension_isIso_lift_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : DenseAlong (pullback.fst y y) U)
    (hU₂ : DenseAlong (pullback.snd y y) U)
    (hΦ : IsOpenImmersion (firstMultiplicationChart y U m))
    (hΦ₁ : DenseAlong (pullback.fst y y) (Set.range (firstMultiplicationChart y U m)))
    (hΦ₂ : DenseAlong (pullback.snd y y) (Set.range (firstMultiplicationChart y U m)))
    (hΨ : IsOpenImmersion (secondMultiplicationChart y U m))
    (hΨ₁ : DenseAlong (pullback.fst y y) (Set.range (secondMultiplicationChart y U m)))
    (hΨ₂ : DenseAlong (pullback.snd y y) (Set.range (secondMultiplicationChart y U m)))
    (hassoc : PartialMulAssoc y U m)
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ →
        (pullback.snd y y).base q ∈ Y₀ → q ∈ U) :
    ∃ M : SchemeHomOver (pullback.fst y y ≫ y) y,
      U.ι ≫ M.val = m.val ∧
      IsIso (pullback.lift (f := y) (g := y) (pullback.fst y y) M.val M.property.symm) ∧
      IsIso (pullback.lift (f := y) (g := y) M.val (pullback.snd y y)
          (M.property.trans pullback.condition)) := by
  have : Surjective y := ⟨fun s => ⟨a s, congrArg (fun i : Spec (.of R) ⟶ Spec (.of R) => i s) ha⟩⟩
  have : IsOpenImmersion (firstMultiplicationChart y U m) := hΦ
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  obtain ⟨G, γ, closed, -, image, open12, open13, open23, -⟩ :=
    exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      y U m hU₁ hU₂ hΦ hΦ₁ hΦ₂ hΨ hΨ₁ hΨ₂ hassoc
  let π := γ ≫ firstSecondProjection y
  let l := pullback.fst y y
  let r := pullback.snd y y
  have base : l ≫ y = r ≫ y := pullback.condition
  have dense :=
    AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure.dense_of_forall_dense_fibre
      l.base (U : Set ↑(pullback y y)) hU₁
  -- The first projection is an open immersion. Its range already
  -- contains the image of the entire smooth product cover by continuity.
  have : IsIso π := by
    obtain ⟨T, p, u, v, w, sm, covers, first, last, mid, ab, c⟩ :=
      productCover y U m hU₁ hΦ₂ (fun q h k => hY₀U q (hY₀ _ h) (hY₀ _ k))
    let g := pullback.lift (f := l ≫ y) (g := y) p (w ≫ m.val)
      (by rw [Category.assoc, m.property, reassoc_of% ab, m.property, reassoc_of% first])
    let W := p ⁻¹ᵁ U
    let d := p.resLE U W le_rfl
    have dp : d ≫ U.ι = W.ι ≫ p := Scheme.Hom.resLE_comp_ι _ _
    have agrees : W.ι ≫ g = d ≫ multiplicationGraph y U m := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, dp]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          ← Category.assoc]
        exact forgetBase y U m hassoc (W.ι ≫ u) (W.ι ≫ v) (W.ι ≫ w) d
          (by rw [Category.assoc, mid, Category.assoc])
          (by rw [Category.assoc, ab, Category.assoc])
          (by rw [Category.assoc, c, Category.assoc])
          (by rw [reassoc_of% dp, first, Category.assoc])
          (by rw [reassoc_of% dp, last, Category.assoc])
    rw [isIso_iff_isOpenImmersion_and_surjective]
    refine ⟨open12, ⟨fun q => ?_⟩⟩
    obtain ⟨t, rfl⟩ := p.surjective q
    have inside : g t ∈ Set.range γ.base := by
      rw [image]
      have allW : Dense (W : Set T) := dense.preimage p.isOpenMap
      have ht : g t ∈ closure (g '' (W : Set T)) :=
        image_closure_subset_closure_image g.continuous ⟨t, allW t, rfl⟩
      refine closure_mono ?_ ht
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨d ⟨x, hx⟩, congrArg (fun f : (W : Scheme.{u}) ⟶ tripleFiberProduct y =>
        f ⟨x, hx⟩) agrees.symm⟩
    obtain ⟨z, hz⟩ := inside
    refine ⟨z, ?_⟩
    change firstSecondProjection y (γ z) = p t
    rw [hz, ← Scheme.Hom.comp_apply, pullback.lift_fst]
  let σ := inv π ≫ γ
  have sectionEq : σ ≫ firstSecondProjection y = 𝟙 _ := by
    rw [show σ = inv π ≫ γ from rfl, Category.assoc]
    exact IsIso.inv_hom_id π
  let M : SchemeHomOver (l ≫ y) y :=
    ⟨σ ≫ pullback.snd (l ≫ y) y, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, sectionEq, Category.id_comp]⟩
  have agree : U.ι ≫ M.val = m.val := by
    have : IsReduced (U : Scheme.{u}) :=
      isReduced_of_smooth_of_isReduced (U.ι ≫ l ≫ y)
    obtain ⟨a, h⟩ := exists_lift_of_isClosedImmersion (multiplicationGraph y U m) γ
      (by rw [image]; exact subset_closure)
    have eq : a ≫ π = U.ι := by
      change a ≫ γ ≫ firstSecondProjection y = _
      rw [← Category.assoc, h, pullback.lift_fst]
    change U.ι ≫ (inv π ≫ γ) ≫ pullback.snd _ _ = _
    conv_lhs => rw [← eq]
    rw [Category.assoc a π, Category.assoc (inv π) γ, IsIso.hom_inv_id_assoc,
      ← Category.assoc a γ, h, pullback.lift_snd]
  let L := pullback.lift (f := y) (g := y) l M.val M.property.symm
  let H := pullback.lift (f := y) (g := y) M.val r (M.property.trans base)
  have left : IsOpenImmersion L := by
    have id : L = inv π ≫ γ ≫ firstThirdProjection y := by
      rw [← Category.assoc]
      change L = σ ≫ firstThirdProjection y
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc, sectionEq, Category.id_comp]
      · simp only [L, M, l, firstThirdProjection, coordinateWithThird, pairOverBase,
          Category.assoc, pullback.lift_snd]
    rw [id]
    exact inferInstanceAs (IsOpenImmersion (inv π ≫ γ ≫ firstThirdProjection y))
  have right : IsOpenImmersion H := by
    have id : H = inv π ≫ (γ ≫ secondThirdProjection y) ≫ (pullbackSymmetry y y).hom := by
      rw [Category.assoc γ, ← Category.assoc (inv π)]
      change H = σ ≫ secondThirdProjection y ≫ (pullbackSymmetry y y).hom
      apply pullback.hom_ext
      · simp only [H, M, l, secondThirdProjection, coordinateWithThird, pairOverBase,
          Category.assoc, pullbackSymmetry_hom_comp_fst,
          pullback.lift_fst, pullback.lift_snd]
      · rw [pullback.lift_snd, Category.assoc σ, Category.assoc (secondThirdProjection y),
          pullbackSymmetry_hom_comp_snd, pullback.lift_fst, ← Category.assoc, sectionEq,
          Category.id_comp]
    rw [id]
    infer_instance
  have : UniversallyOpen M.val := by
    rw [show M.val = L ≫ r from (pullback.lift_snd _ _ _).symm]
    infer_instance
  have assoc {T : Scheme.{u}} (u v p q : T ⟶ pullback y y)
      (e : u ≫ r = v ≫ l) (a : p ≫ l = u ≫ M.val) (b : p ≫ r = v ≫ r)
      (c : q ≫ l = u ≫ l) (d : q ≫ r = v ≫ M.val) : p ≫ M.val = q ≫ M.val := by
    let D : (pullback y y).Opens := ⊤
    have : IsIso D.ι := inferInstanceAs (IsIso (pullback y y).topIso.hom)
    let N : SchemeHomOver (D.ι ≫ l ≫ y) y := ⟨D.ι ≫ M.val, by rw [Category.assoc, M.property]⟩
    have : UniversallyOpen N.val := inferInstanceAs (UniversallyOpen (D.ι ≫ M.val))
    have extendsLaw : (pullback y y).homOfLE (show U ≤ D from le_top) ≫ N.val = m.val := by
      change (pullback y y).homOfLE (show U ≤ D from le_top) ≫ D.ι ≫ M.val = m.val
      rw [Scheme.homOfLE_ι_assoc, agree]
    have key := forgetBase y D N
      (fun t => AbelianVarieties.NOSProofs.QuasiFiniteLawExtension.LawExtension.assoc_ext
        y D N U m le_top extendsLaw hassoc dense t)
      (u ≫ inv D.ι) (v ≫ inv D.ι) (p ≫ inv D.ι) (q ≫ inv D.ι)
      (by simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using e)
      (by simpa only [N, Category.assoc, IsIso.inv_hom_id_assoc] using a)
      (by simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using b)
      (by simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using c)
      (by simpa only [N, Category.assoc, IsIso.inv_hom_id_assoc] using d)
    simpa only [N, Category.assoc, IsIso.inv_hom_id_assoc] using key
  -- Factor each shear through two copies of its original partial chart.
  -- Associativity composes the two local solutions to the division problem.
  refine ⟨M, agree, (isIso_iff_isOpenImmersion_and_surjective L).mpr ⟨left, ?_⟩,
    (isIso_iff_isOpenImmersion_and_surjective H).mpr ⟨right, ?_⟩⟩
  · let A := firstMultiplicationChart y U m
    obtain ⟨T, p, u, v, -, surj, fst, snd, mid, -⟩ := middle y A A hΦ₁ hΦ₂
    rw [show A ≫ l = U.ι ≫ l from pullback.lift_fst _ _ _] at fst mid
    rw [show A ≫ r = m.val from pullback.lift_snd _ _ _, ← agree] at snd mid
    let x := u ≫ U.ι
    let z := v ≫ U.ι
    have e : x ≫ M.val = z ≫ l := by simpa only [x, z, Category.assoc] using mid
    let d := pullback.lift (f := y) (g := y) (x ≫ r) (z ≫ r)
      (by
        have hbase := congrArg (· ≫ y) e
        simpa only [Category.assoc, M.property, base] using hbase)
    let w := pullback.lift (f := y) (g := y) (x ≫ l) (d ≫ M.val)
      (by rw [Category.assoc x l, Category.assoc d M.val, M.property,
        ← Category.assoc d l, pullback.lift_fst, Category.assoc x r, base])
    have val := assoc x d z w (pullback.lift_fst _ _ _).symm e.symm
      (pullback.lift_snd _ _ _).symm (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have fac : w ≫ L = p := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, fst]
        exact Category.assoc _ _ _
      · rw [Category.assoc, pullback.lift_snd, ← val, snd]
        exact Category.assoc _ _ _
    refine ⟨fun t => ?_⟩
    obtain ⟨b, rfl⟩ := p.surjective t
    exact ⟨w b, congrArg (fun q : T ⟶ pullback y y => q b) fac⟩
  · let B := secondMultiplicationChart y U m
    obtain ⟨T, p, u, v, -, surj, fst, snd, mid, -⟩ := middle y B B hΨ₁ hΨ₂
    rw [show B ≫ l = m.val from pullback.lift_fst _ _ _, ← agree] at fst mid
    rw [show B ≫ r = U.ι ≫ r from pullback.lift_snd _ _ _] at snd mid
    let x := u ≫ U.ι
    let z := v ≫ U.ι
    have e : x ≫ r = z ≫ M.val := by simpa only [x, z, Category.assoc] using mid
    let d := pullback.lift (f := y) (g := y) (x ≫ l) (z ≫ l)
      (by
        have hbase := congrArg (· ≫ y) e
        simpa only [Category.assoc, M.property, base] using hbase)
    let w := pullback.lift (f := y) (g := y) (d ≫ M.val) (z ≫ r)
      (by rw [Category.assoc d M.val, M.property, base, ← Category.assoc d r,
        pullback.lift_snd, Category.assoc z l, Category.assoc z r, base])
    have val := assoc d z w x (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
      (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _).symm e
    have fac : w ≫ H = p := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, val, fst]
        exact Category.assoc _ _ _
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, snd]
        exact Category.assoc _ _ _
    refine ⟨fun t => ?_⟩
    obtain ⟨b, rfl⟩ := p.surjective t
    exact ⟨w b, congrArg (fun q : T ⟶ pullback y y => q b) fac⟩

end
end NeronModelInfra
end

section

namespace NeronModelInfra

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology

/-- An associative operation with surjective translations on a pointed
set is a group. Only translations by the chosen point need to be
surjective on the left. -/
@[instance_reducible]
private noncomputable def groupFromTranslations {A : Type*} (mul : A → A → A) (a : A)
    (assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (left : Function.Surjective (mul a))
    (right : ∀ x, Function.Surjective (fun y => mul y x)) : Group A :=
  let e := (right a a).choose
  let : Mul A := ⟨mul⟩
  let : One A := ⟨e⟩
  let : Inv A := ⟨fun x => (right x e).choose⟩
  Group.ofLeftAxioms assoc (by
    intro x
    obtain ⟨b, rfl⟩ := left x
    change mul e (mul a b) = mul a b
    have ea : mul e a = a := (right a a).choose_spec
    rw [← assoc, ea]) (fun x => (right x e).choose_spec)

/-- Solve both coordinate equations of an invertible chart on the
fibre product simultaneously. -/
private theorem solveChart {B T Y : Scheme.{u}} {y : Y ⟶ B} {t : T ⟶ B}
    (F : pullback y y ⟶ pullback y y) [IsIso F] (x z : SchemeHomOver t y) :
    ∃ w : T ⟶ pullback y y, w ≫ F ≫ pullback.fst y y = x.val ∧
      w ≫ F ≫ pullback.snd y y = z.val := by
  refine ⟨pairOverBase x z ≫ inv F, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]

theorem exists_relativeGroupLaw_mul_eq_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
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
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    (Y₀ : Y.Opens)
    (hY₀ : ∀ p : Y, (∀ p' : Y, p' ⤳ p → y.base p' = y.base p → p' = p) → p ∈ Y₀)
    (hY₀U : ∀ q : ↑(pullback y y), (pullback.fst y y).base q ∈ Y₀ →
        (pullback.snd y y).base q ∈ Y₀ → q ∈ U) :
    ∃ L : RelativeGroupLaw R y,
      ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫
          pullback.fst y y ≫ y))
        (b c d : SchemeHomOver t y),
        b.val = w.val ≫ U.ι ≫ pullback.fst y y → c.val = w.val ≫ U.ι ≫ pullback.snd y y →
        d.val = w.val ≫ m.val →
        L.mul t b c = d := by
  obtain ⟨M, hMm, hΦM, hΨM⟩ :=
    exists_mul_extension_isIso_lift_of_forall_dense_preimage_fibre_of_forall_mem_opens_of_section
      y U m hU₁ hU₂ hΦ hΦ₁ hΦ₂ hΨ hΨ₁ hΨ₂ hassoc a ha Y₀ hY₀ hY₀U
  let L := pullback.lift (f := y) (g := y) (pullback.fst y y) M.val M.property.symm
  let P := pullback.lift (f := y) (g := y) M.val (pullback.snd y y)
    (M.property.trans pullback.condition)
  have : IsIso L := hΦM
  have : IsIso P := hΨM
  let mul {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x z : SchemeHomOver t y) :
      SchemeHomOver t y :=
    ⟨pairOverBase x z ≫ M.val, by
      rw [Category.assoc, M.property, pullback.lift_fst_assoc, x.property]⟩
  -- Apply the extension lemma to the whole product. This avoids a
  -- second density argument on triples.
  let D : (pullback y y).Opens := ⊤
  have : IsIso D.ι := inferInstanceAs (IsIso (pullback y y).topIso.hom)
  let N : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y :=
    ⟨D.ι ≫ M.val, by rw [Category.assoc, M.property]⟩
  have : UniversallyOpen M.val := by
    rw [show M.val = L ≫ pullback.snd y y from (pullback.lift_snd _ _ _).symm]
    infer_instance
  have : UniversallyOpen N.val := inferInstanceAs (UniversallyOpen (D.ι ≫ M.val))
  have extendsLaw : (pullback y y).homOfLE (show U ≤ D from le_top) ≫ N.val = m.val := by
    change (pullback y y).homOfLE (show U ≤ D from le_top) ≫ D.ι ≫ M.val = m.val
    rw [Scheme.homOfLE_ι_assoc, hMm]
  have large :=
    AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure.dense_of_forall_dense_fibre
      (pullback.fst y y).base (U : Set ↑(pullback y y)) hU₁
  have assoc {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x b c : SchemeHomOver t y) :
      mul (mul x b) c = mul x (mul b c) := by
    let w (s r : SchemeHomOver t y) : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y) :=
      ⟨pairOverBase s r ≫ inv D.ι, by
        rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst_assoc, s.property]⟩
    have first (s r : SchemeHomOver t y) :
        (w s r).val ≫ D.ι ≫ pullback.fst y y = s.val := by
      simp only [w, pairOverBase, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
    have second (s r : SchemeHomOver t y) :
        (w s r).val ≫ D.ι ≫ pullback.snd y y = r.val := by
      simp only [w, pairOverBase, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]
    have value (s r : SchemeHomOver t y) : (w s r).val ≫ N.val = (mul s r).val := by
      simp only [w, N, mul, Category.assoc, IsIso.inv_hom_id_assoc]
    apply Subtype.ext
    rw [← value (mul x b) c, ← value x (mul b c)]
    exact AbelianVarieties.NOSProofs.QuasiFiniteLawExtension.LawExtension.assoc_ext
      y D N U m le_top extendsLaw hassoc large t (w x b) (w b c) (w (mul x b) c) (w x (mul b c))
      ((second x b).trans (first b c).symm)
      ((first _ _).trans (value x b).symm)
      ((second _ _).trans (second b c).symm)
      ((first _ _).trans (first x b).symm)
      ((second _ _).trans (value b c).symm)
  have left {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t y) :
      Function.Surjective (mul x) := by
    intro z
    obtain ⟨w, h, hz⟩ := solveChart L x z
    rw [show L ≫ pullback.fst y y = pullback.fst y y from pullback.lift_fst _ _ _] at h
    rw [show L ≫ pullback.snd y y = M.val from pullback.lift_snd _ _ _] at hz
    let b : SchemeHomOver t y := ⟨w ≫ pullback.snd y y, by
      rw [Category.assoc, ← pullback.condition, ← Category.assoc, h, x.property]⟩
    have pair : pairOverBase x b = w := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, h]
      · exact pullback.lift_snd _ _ _
    refine ⟨b, Subtype.ext ?_⟩
    change pairOverBase x b ≫ M.val = z.val
    rw [pair, hz]
  have right {T : Scheme.{u}} {t : T ⟶ Spec (.of R)} (x : SchemeHomOver t y) :
      Function.Surjective (fun b => mul b x) := by
    intro z
    obtain ⟨w, hz, h⟩ := solveChart P z x
    rw [show P ≫ pullback.snd y y = pullback.snd y y from pullback.lift_snd _ _ _] at h
    rw [show P ≫ pullback.fst y y = M.val from pullback.lift_fst _ _ _] at hz
    let b : SchemeHomOver t y := ⟨w ≫ pullback.fst y y, by
      rw [Category.assoc, pullback.condition, ← Category.assoc, h, x.property]⟩
    have pair : pairOverBase b x = w := by
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · rw [pullback.lift_snd, h]
    refine ⟨b, Subtype.ext ?_⟩
    change pairOverBase b x ≫ M.val = z.val
    rw [pair, hz]
  let groups (T : Scheme.{u}) (t : T ⟶ Spec (.of R)) : Group (SchemeHomOver t y) :=
    let seed : SchemeHomOver t y := ⟨t ≫ a, by rw [Category.assoc, ha, Category.comp_id]⟩
    groupFromTranslations mul seed assoc (left seed) right
  refine ⟨RelativeGroupLaw.ofPointGroups groups ?_, ?_⟩
  · intro T T' t t' ψ hψ b c
    apply Subtype.ext
    change ψ ≫ pairOverBase b c ≫ M.val =
      pairOverBase (GoodReductionJacobian.schemeHomOverComp ψ hψ b)
        (GoodReductionJacobian.schemeHomOverComp ψ hψ c) ≫ M.val
    rw [← Category.assoc]
    apply congrArg (· ≫ M.val)
    apply pullback.hom_ext <;>
      simp only [pairOverBase, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        GoodReductionJacobian.schemeHomOverComp_coe]
  · intro T t w b c d hb hc hd
    have pair : pairOverBase b c = w.val ≫ U.ι := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, hb]
      · rw [pullback.lift_snd, Category.assoc, hc]
    apply Subtype.ext
    change pairOverBase b c ≫ M.val = d.val
    rw [pair, Category.assoc, hMm, hd]

end
end NeronModelInfra
end

section

namespace NeronModelInfra

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication (range_comp_base)
open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure (dense_of_forall_dense_fibre)
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (exists_lift_of_isClosedImmersion)

/-- A continuous extension on a larger open has values in the closure of
the original image, irrespective of the target. -/
private theorem extendedRange {X Z : Scheme.{u}} {U D : X.Opens}
    (sub : U ≤ D) (large : Dense (U : Set X))
    {a : (U : Scheme.{u}) ⟶ Z} {b : (D : Scheme.{u}) ⟶ Z}
    (agree : X.homOfLE sub ≫ b = a) : Set.range b.base ⊆ closure (Set.range a.base) := by
  rw [← agree, range_comp_base]
  rintro _ ⟨x, rfl⟩
  apply image_closure_subset_closure_image b.continuous
  refine ⟨x, ?_, rfl⟩
  rw [D.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, ← range_comp_base,
    Scheme.homOfLE_ι, Scheme.Opens.range_ι]
  exact large (D.ι x)

theorem isOpenImmersion_lift_and_forall_comp_eq_of_homOfLE_comp_eq_of_forall_dense_preimage_fibre
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [Smooth y] [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hΦ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)))
    (hΦ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΦ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (U.ι ≫ pullback.fst y y) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base)))
    (hΨ : IsOpenImmersion
      (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (hΨ₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) m.val (U.ι ≫ pullback.snd y y)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)))
    (hΨ₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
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
    (D : (pullback y y).Opens) (hUD : U ≤ D)
    (M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y)
    (hM : (pullback y y).homOfLE hUD ≫ M.val = m.val) :
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (D : Set ↑(pullback y y)))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (D : Set ↑(pullback y y)))) ∧
      IsOpenImmersion
          (pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.val
            ((Category.assoc _ _ _).trans M.property.symm)) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.val
            ((Category.assoc _ _ _).trans M.property.symm)).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) (D.ι ≫ pullback.fst y y) M.val
            ((Category.assoc _ _ _).trans M.property.symm)).base))) ∧
      IsOpenImmersion
          (pullback.lift (f := y) (g := y) M.val (D.ι ≫ pullback.snd y y)
            (M.property.trans (by rw [Category.assoc, pullback.condition]))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) M.val (D.ι ≫ pullback.snd y y)
            (M.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ x, Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} →
          ↑(pullback y y)) ⁻¹'
          (Set.range (pullback.lift (f := y) (g := y) M.val (D.ι ≫ pullback.snd y y)
            (M.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
          (u v p q : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y)),
        u.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ D.ι ≫ pullback.fst y y →
        p.val ≫ D.ι ≫ pullback.fst y y = u.val ≫ M.val →
        p.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ D.ι ≫ pullback.snd y y →
        q.val ≫ D.ι ≫ pullback.fst y y = u.val ≫ D.ι ≫ pullback.fst y y →
        q.val ≫ D.ι ≫ pullback.snd y y = v.val ≫ M.val →
        p.val ≫ M.val = q.val ≫ M.val) := by
  have large := dense_of_forall_dense_fibre (pullback.fst y y).base
    (U : Set ↑(pullback y y)) hU₁
  let i := (pullback y y).homOfLE hUD
  have restrictGraph : i ≫ multiplicationGraph y D M = multiplicationGraph y U m := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      exact Scheme.homOfLE_ι _ _
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact hM
  obtain ⟨G, γ, closed, -, image, ab, ac, bc, -⟩ :=
    exists_isClosedImmersion_range_eq_closure_isOpenImmersion_of_forall_dense_preimage_fibre
      y U m hU₁ hU₂ hΦ hΦ₁ hΦ₂ hΨ hΨ₁ hΨ₂ hassoc
  have : IsReduced (D : Scheme.{u}) :=
    isReduced_of_smooth_of_isReduced (D.ι ≫ pullback.fst y y ≫ y)
  obtain ⟨j, hj⟩ := exists_lift_of_isClosedImmersion (multiplicationGraph y D M) γ
    (by rw [image]; exact extendedRange hUD large restrictGraph)
  have : IsOpenImmersion (j ≫ γ ≫ firstSecondProjection y) := by
    rw [← Category.assoc, hj, pullback.lift_fst]
    infer_instance
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j (γ ≫ firstSecondProjection y)
  -- Every open projection of the closed graph yields an open chart
  -- extending the corresponding projection of the original graph.
  have project (π : tripleFiberProduct y ⟶ pullback y y)
      (op : IsOpenImmersion (γ ≫ π)) (a : (U : Scheme.{u}) ⟶ pullback y y)
      (b : (D : Scheme.{u}) ⟶ pullback y y)
      (ha : multiplicationGraph y U m ≫ π = a)
      (hb : multiplicationGraph y D M ≫ π = b) :
      IsOpenImmersion b ∧ Set.range a.base ⊆ Set.range b.base := by
    constructor
    · rw [← hb, ← hj, Category.assoc]
      infer_instance
    · rw [← ha, ← restrictGraph, Category.assoc, hb]
      rintro _ ⟨x, rfl⟩
      exact ⟨i x, rfl⟩
  have left (V : (pullback y y).Opens) (n : SchemeHomOver (V.ι ≫ pullback.fst y y ≫ y) y) :
      multiplicationGraph y V n ≫ firstThirdProjection y = firstMultiplicationChart y V n := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  have right (V : (pullback y y).Opens) (n : SchemeHomOver (V.ι ≫ pullback.fst y y ≫ y) y) :
      multiplicationGraph y V n ≫ secondThirdProjection y ≫ (pullbackSymmetry y y).hom =
        secondMultiplicationChart y V n := by
    apply pullback.hom_ext <;>
      simp only [Category.assoc, pullbackSymmetry_hom_comp_fst, pullbackSymmetry_hom_comp_snd,
        pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  obtain ⟨openL, inclL⟩ := project (firstThirdProjection y) ac _ _ (left U m) (left D M)
  obtain ⟨openR, inclR⟩ := project (secondThirdProjection y ≫ (pullbackSymmetry y y).hom)
    (by rw [← Category.assoc]; infer_instance) _ _ (right U m) (right D M)
  have : UniversallyOpen M.val :=
    AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts.universallyOpen_m y D M
  refine ⟨fun x => (hU₁ x).mono (Set.preimage_mono hUD),
    fun x => (hU₂ x).mono (Set.preimage_mono hUD), openL,
    fun x => (hΦ₁ x).mono (Set.preimage_mono inclL),
    fun x => (hΦ₂ x).mono (Set.preimage_mono inclL), openR,
    fun x => (hΨ₁ x).mono (Set.preimage_mono inclR),
    fun x => (hΨ₂ x).mono (Set.preimage_mono inclR), ?_⟩
  intro T t
  exact AbelianVarieties.NOSProofs.QuasiFiniteLawExtension.LawExtension.assoc_ext
    y D M U m hUD hM hassoc large t

end
end NeronModelInfra
end
