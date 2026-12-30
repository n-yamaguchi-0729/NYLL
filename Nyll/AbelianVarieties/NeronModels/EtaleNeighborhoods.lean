/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.NeronModels.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Tactic.Choose
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.NeronModels.Multiplication
public import Nyll.AbelianVarieties.NeronModels.Translates
public import Nyll.SchemeTheory.LocalGeometry.DVRLifts
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.HomotopySequenceSteinCover
public import Nyll.SchemeTheory.RingTheory.Henselian.ModuleFinite

/-! # Finite étale neighborhoods extending a partial group law -/

@[expose] public section

section

namespace AbelianVarieties.NOSProofs.EtaleTranslationDomains

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece
  (bS Y1 y1 p1 P1 pi1 pi1_fst pi1_snd isPullback_pi1_fst lamFst lamFst_fst lamFst_snd
    isPullback_lamFst)
open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement
  (Strict specMap_apply_ne_closedPoint)
open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity
  (dense_preimage_of_isPullback dense_fibre_of_isPullback)
open AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure
  (dense_of_forall_dense_fibre)
open AbelianVarieties.NOSProofs.QuasiFiniteTranslationGluing.TranslationGluing
  (exists_sup_extension)

universe u

/-- An open chart with a common dense restriction contributes to the maximal
domain. It need not be dense in the ambient scheme. -/
private theorem absorb {S Z X T : Scheme.{u}} [IsReduced X] [Z.IsSeparated]
    (p : X ⟶ S) (z : Z ⟶ S) [IsSeparated z]
    (r : X.PartialMap Z) («over» : r.hom ≫ z = r.domain.ι ≫ p)
    (j : T ⟶ X) [IsOpenImmersion j] (g : T ⟶ Z) (hg : g ≫ z = j ≫ p)
    (A : T.Opens) (large : Dense (A : Set T)) (b : (A : Scheme.{u}) ⟶ r.domain)
    (hb : b ≫ r.domain.ι = A.ι ≫ j) (same : b ≫ r.hom = A.ι ≫ g) :
    Set.range j.base ⊆ (r.toRationalMap.domain : Set X) := by
  let k := A.ι ≫ j
  let W := k.opensRange
  have left : W ≤ r.domain := by
    rintro _ ⟨x, rfl⟩
    change (A.ι ≫ j) x ∈ r.domain
    rw [← hb, Scheme.Hom.comp_apply]
    exact (b x).property
  have right : W ≤ j.opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨A.ι x, rfl⟩
  have closure : ((r.domain ⊓ j.opensRange : X.Opens) : Set X) ⊆ closure (W : Set X) := by
    rintro _ ⟨_, t, rfl⟩
    apply closure_mono (s := j '' (A : Set T))
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    exact image_closure_subset_closure_image j.continuous ⟨t, large t, rfl⟩
  have identity : X.homOfLE left ≫ r.hom = X.homOfLE right ≫ j.isoOpensRange.inv ≫ g := by
    have l : k.isoOpensRange.hom ≫ X.homOfLE left = b := by
      rw [← cancel_mono r.domain.ι, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.isoOpensRange_hom_ι, hb]
    have h : k.isoOpensRange.hom ≫ X.homOfLE right ≫ j.isoOpensRange.inv = A.ι := by
      rw [← cancel_mono j, Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
        Scheme.homOfLE_ι, Scheme.Hom.isoOpensRange_hom_ι]
    rw [← cancel_epi k.isoOpensRange.hom, reassoc_of% l, reassoc_of% h, same]
  obtain ⟨G, old, -, -⟩ := exists_sup_extension p z _ _ r.hom (j.isoOpensRange.inv ≫ g)
    «over» (by rw [Category.assoc, hg, Scheme.Hom.isoOpensRange_inv_comp_assoc])
    W left right closure identity
  let a : X.PartialMap Z := ⟨r.domain ⊔ j.opensRange, r.dense_domain.mono le_sup_left, G⟩
  have eq : a.toRationalMap = r.toRationalMap := by
    apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
    refine ⟨r.domain, r.dense_domain, le_sup_left, le_rfl, ?_⟩
    simp only [Scheme.PartialMap.restrict_hom, a, old, Scheme.homOfLE_rfl, Category.id_comp]
  rw [← eq]
  exact fun _ h => a.le_domain_toRationalMap (Or.inr h)

/-- Lift a point of the image in the special fibre, then retain the entire
nonempty fibre product as the test scheme. -/
private theorem hit {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] {Y W : Scheme.{u}} (f : Y ⟶ Spec (.of B)) [Smooth f]
    [Nonempty W] (s : Spec (.of B)) (closed : s = IsLocalRing.closedPoint B)
    (d : W ⟶ f.fiber s) [UniversallyOpen d] :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C)
      (_ : Algebra B C) (_ : Module.Finite B C) (_ : Algebra.Etale B C)
      (_ : Module.FaithfullyFlat B C) (a : Spec (.of C) ⟶ Y),
      a ≫ f = bS B C ∧ Nonempty ↥(pullback (d ≫ f.fiberι s) a) := by
  obtain ⟨O, op, eq⟩ := (f.fiberι s).isEmbedding.isInducing.isOpen_iff.mp d.isOpenMap.isOpen_range
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  have mem (x : f.fiber s) : f (f.fiberι s x) = s := by
    change f.fiberι s x ∈ f ⁻¹' {s}
    rw [← Scheme.Hom.range_fiberι]
    exact ⟨x, rfl⟩
  have inside : f.fiberι s (d w) ∈ O := by
    rw [← Set.mem_preimage, eq]
    exact ⟨w, rfl⟩
  obtain ⟨C, _, _, _, _, _, _, _, loc, _, a, -, ha, ho⟩ :=
    Smooth.exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
      f ⟨O, op⟩ _ ((mem _).trans closed) inside
  let t := IsLocalRing.closedPoint C
  have ha' : a t ∈ Set.range (f.fiberι s) := by
    rw [Scheme.Hom.range_fiberι]
    change (a ≫ f) t = s
    have : IsLocalHom (CommRingCat.ofHom (algebraMap B C)).hom := loc
    rw [ha, closed]
    exact Spec_closedPoint
  obtain ⟨x, hx⟩ := ha'
  have good : x ∈ Set.range d.base := by
    rw [← eq, Set.mem_preimage, hx]
    exact ho
  obtain ⟨v, rfl⟩ := good
  obtain ⟨q, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := d ≫ f.fiberι s) (g := a) v t hx
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, a, ha, ⟨q⟩⟩

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} {y : Y ⟶ Spec (.of R)}
  {U : (pullback y y).Opens} {m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y}

noncomputable section

/-- Fixing the right coordinate is the left-coordinate chart followed by symmetry. -/
private def rightChart {T : Scheme.{u}} (c : T ⟶ Spec (.of R)) (x : T ⟶ Y) (hx : x ≫ y = c) :=
  lamFst y c x hx ≫ (pullbackSymmetry y y).hom

private theorem rightSquare {T : Scheme.{u}} (c : T ⟶ Spec (.of R)) (x : T ⟶ Y)
    (hx : x ≫ y = c) :
    IsPullback (pullback.snd y c) (rightChart c x hx) x (pullback.snd y y) := by
  have eq : rightChart c x hx ≫ pullback.snd y y = pullback.snd y c ≫ x := by
    rw [rightChart, Category.assoc, pullbackSymmetry_hom_comp_snd, lamFst_fst]
  refine IsPullback.of_bot (v₂₁ := pullback.fst y y) (v₂₂ := y) (h₃₁ := y)
    ?_ eq.symm (IsPullback.of_hasPullback y y).flip
  rw [rightChart, Category.assoc, pullbackSymmetry_hom_comp_fst, lamFst_snd, hx]
  exact (IsPullback.of_hasPullback y c).flip

variable {B : Type u} [CommRing B] [Algebra R B]
local notation "F" => pullback.fst (y1 y B) (y1 y B)
local notation "G" => pullback.snd (y1 y B) (y1 y B)

/-- A pullback along a geometric lift of a point maps openly to the fibre. -/
private theorem openToFibre {S Z A T : Scheme.{u}} (g : Z ⟶ S) (s : S)
    (k : T ⟶ Spec (S.residueField s)) {a : A ⟶ Z} {t : A ⟶ T}
    (sq : IsPullback a t g (k ≫ S.fromSpecResidueField s)) :
    ∃ e : A ⟶ g.fiber s, UniversallyOpen e ∧ e ≫ g.fiberι s = a := by
  have : Subsingleton ↥(Spec (S.residueField s)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum (S.residueField s)))
  have : UniversallyOpen k := inferInstance
  let e := pullbackLeftPullbackSndIso g (S.fromSpecResidueField s) k
  let f := pullback.fst (pullback.snd g (S.fromSpecResidueField s)) k
  have : UniversallyOpen f := UniversallyOpen.fst _ k
  have ho : UniversallyOpen (e.inv ≫ f) :=
    MorphismProperty.comp_mem (@UniversallyOpen) e.inv f inferInstance ‹UniversallyOpen f›
  refine ⟨sq.isoPullback.hom ≫ e.inv ≫ f, ?_, ?_⟩
  · exact MorphismProperty.comp_mem (@UniversallyOpen) sq.isoPullback.hom _ inferInstance ho
  have h : f ≫ g.fiberι s = e.hom ≫ pullback.fst g (k ≫ S.fromSpecResidueField s) :=
    (pullbackLeftPullbackSndIso_hom_fst _ _ _).symm
  erw [Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc, sq.isoPullback_hom_fst]

/-- On the fibre of multiplication over x, the two projections are open
immersions by the two graph hypotheses. Impose membership of (b,v) in U
on this fibre before seeking a lift of a. -/
private theorem decomposition [Smooth y] [IsDomain B] [IsDiscreteValuationRing B]
    [HenselianLocalRing B] (law : Strict y U m) (q : P1 y B)
    (special : (F ≫ y1 y B) q = IsLocalRing.closedPoint B) :
    ∃ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C)
      (_ : Algebra B C) (_ : Module.Finite B C) (_ : Algebra.Etale B C)
      (_ : Module.FaithfullyFlat B C) (a : Spec (.of C) ⟶ Y)
      (T : Scheme.{u}) (t : T ⟶ Spec (.of C)) (u v : T ⟶ U) (p : T ⟶ P1 y B),
      a ≫ y = bS B C ≫ bS R B ∧ u ≫ U.ι ≫ pullback.fst y y = t ≫ a ∧
      v ≫ U.ι ≫ pullback.fst y y = u ≫ U.ι ≫ pullback.snd y y ∧
      p ≫ F ≫ p1 y B = u ≫ m.val ∧ p ≫ G ≫ p1 y B = v ≫ U.ι ≫ pullback.snd y y ∧
      p ≫ F ≫ y1 y B = t ≫ bS B C ∧ q ∈ Set.range p.base := by
  let pt := (P1 y B).fromSpecResidueField q
  let d := pt ≫ F ≫ y1 y B
  let c := d ≫ bS R B
  let x := pt ≫ F ≫ p1 y B
  let v := pt ≫ G ≫ p1 y B
  have hx : x ≫ y = c := by
    simp only [x, p1, c, d, y1, Category.assoc, pullback.condition (f := y) (g := bS R B)]
  have hv : v ≫ y = c := by
    simp only [v, p1, c, d, y1, Category.assoc, pullback.condition]
  let A := pullback m.val x
  let u := pullback.fst m.val x
  let t := pullback.snd m.val x
  have ut : u ≫ m.val = t ≫ x := pullback.condition
  have base : (u ≫ U.ι ≫ pullback.fst y y) ≫ y = t ≫ c := by
    rw [Category.assoc, Category.assoc]
    exact (congrArg (u ≫ ·) m.property.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ y) ut).trans
        ((Category.assoc _ _ _).trans (congrArg (t ≫ ·) hx))))
  let l := pullback.lift (f := y) (g := c) (u ≫ U.ι ≫ pullback.fst y y) t base
  let r := pullback.lift (f := y) (g := c) (u ≫ U.ι ≫ pullback.snd y y) t
    (by rw [Category.assoc, Category.assoc, ← pullback.condition]
        simpa only [Category.assoc] using base)
  have lt : l ≫ pullback.snd y c = t := pullback.lift_snd _ _ _
  have rt : r ≫ pullback.snd y c = t := pullback.lift_snd _ _ _
  have lf : l ≫ pullback.fst y c = u ≫ U.ι ≫ pullback.fst y y := pullback.lift_fst _ _ _
  have rf : r ≫ pullback.fst y c = u ≫ U.ι ≫ pullback.snd y y := pullback.lift_fst _ _ _
  have sqL : IsPullback l u (rightChart c x hx) (firstMultiplicationChart y U m) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd y c) (v₁₃ := x) (h₂₂ := pullback.snd y y)
      ?_ ?_ (rightSquare c x hx)
    · rw [lt, show firstMultiplicationChart y U m ≫ pullback.snd y y = m.val from
        pullback.lift_snd _ _ _]
      exact (IsPullback.of_hasPullback m.val x).flip
    · apply pullback.hom_ext
      · rw [Category.assoc, rightChart, Category.assoc, pullbackSymmetry_hom_comp_fst,
          lamFst_snd, lf, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, rightChart, Category.assoc, pullbackSymmetry_hom_comp_snd,
          lamFst_fst, reassoc_of% lt, Category.assoc, pullback.lift_snd, ut]
  have sqR : IsPullback r u (lamFst y c x hx) (secondMultiplicationChart y U m) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd y c) (v₁₃ := x) (h₂₂ := pullback.fst y y)
      ?_ ?_ (isPullback_lamFst y c x hx)
    · rw [rt, show secondMultiplicationChart y U m ≫ pullback.fst y y = m.val from
        pullback.lift_fst _ _ _]
      exact (IsPullback.of_hasPullback m.val x).flip
    · apply pullback.hom_ext
      · rw [Category.assoc, lamFst_fst, reassoc_of% rt, Category.assoc, pullback.lift_fst, ut]
      · rw [Category.assoc, lamFst_snd, rf, Category.assoc, pullback.lift_snd]
  have : IsOpenImmersion l := MorphismProperty.of_isPullback sqL.flip law.hΦ
  have : IsOpenImmersion r := MorphismProperty.of_isPullback sqR.flip law.hΨ
  have : Nonempty ↥A := by
    have : Nonempty ↥(pullback y c) :=
      ⟨(pullback.lift (f := y) (g := c) x (𝟙 _) (by rw [hx, Category.id_comp]))
      (IsLocalRing.closedPoint ((P1 y B).residueField q))⟩
    have dense := dense_preimage_of_isPullback (pullback.snd y y) _
      (Spec.map ((F ≫ p1 y B).residueFieldMap q)) x
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _).symm
      (rightSquare c x hx) _ (law.hΦ₂ _)
    obtain ⟨w, b, eq⟩ := dense.nonempty
    obtain ⟨a, -, -⟩ := Scheme.exists_preimage_of_isPullback sqL w b eq.symm
    exact ⟨a⟩
  let z := r ≫ rightChart c v hv
  let W := z ⁻¹ᵁ U
  have : Nonempty (W : Scheme.{u}) := by
    have dense := dense_preimage_of_isPullback (pullback.snd y y) _
      (Spec.map ((G ≫ p1 y B).residueFieldMap q)) v
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _).symm
      (rightSquare c v hv) _ (law.hU₂ _)
    obtain ⟨w, hw⟩ := (dense.preimage r.isOpenMap).nonempty
    exact ⟨⟨w, hw⟩⟩
  let a := pullback.lift (f := y) (g := bS R B) (pullback.fst y c) (pullback.snd y c ≫ d)
    (by rw [pullback.condition, Category.assoc])
  have af : a ≫ p1 y B = pullback.fst y c := pullback.lift_fst _ _ _
  have ad : a ≫ y1 y B = pullback.snd y c ≫ d := pullback.lift_snd _ _ _
  have sq : IsPullback a (pullback.snd y c) (y1 y B) d := by
    refine IsPullback.of_right ?_ ad (IsPullback.of_hasPullback y (bS R B))
    rw [af]
    exact IsPullback.of_hasPullback y c
  let s := (F ≫ y1 y B) q
  let k := Spec.map ((F ≫ y1 y B).residueFieldMap q)
  have factor : ∃ e : pullback y c ⟶ (y1 y B).fiber s, UniversallyOpen e ∧
      e ≫ (y1 y B).fiberι s = a := by
    have eq : d = k ≫ (Spec (.of B)).fromSpecResidueField s :=
      (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField _ _).symm
    rw [eq] at sq
    exact openToFibre (y1 y B) s k sq
  obtain ⟨e, openE, he⟩ := factor
  obtain ⟨C, _, _, _, _, _, _, _, sec, secBase, nonempty⟩ :=
    hit (y1 y B) s special (W.ι ≫ l ≫ e)
  let j := (W.ι ≫ l ≫ e) ≫ (y1 y B).fiberι s
  let i := pullback.fst j sec
  let b := pullback.snd j sec
  let h := i ≫ W.ι
  have triangle : h ≫ l ≫ a = b ≫ sec := by
    change (i ≫ W.ι) ≫ l ≫ a = _
    rw [Category.assoc, ← he, ← Category.assoc l, ← Category.assoc W.ι]
    exact pullback.condition
  have zv : z ≫ pullback.snd y y = t ≫ v := by
    rw [show z = r ≫ rightChart c v hv from rfl, rightChart, Category.assoc, Category.assoc,
      pullbackSymmetry_hom_comp_snd, lamFst_fst, reassoc_of% rt]
  have zu : z ≫ pullback.fst y y = u ≫ U.ι ≫ pullback.snd y y := by
    rw [show z = r ≫ rightChart c v hv from rfl, rightChart, Category.assoc, Category.assoc,
      pullbackSymmetry_hom_comp_fst, lamFst_snd, rf]
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, sec ≫ p1 y B, pullback j sec, b, h ≫ u, i ≫ (z ∣_ U),
    h ≫ t ≫ pt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% secBase]
  · have eql := congrArg (· ≫ p1 y B) triangle
    simpa only [Category.assoc, af, lf] using eql
  · simp only [Category.assoc, morphismRestrict_ι_assoc, zu, h, W]
  · simp only [Category.assoc, ut, x]
  · simp only [Category.assoc, morphismRestrict_ι_assoc, zv, v, h, W]
  · have eqd := congrArg (· ≫ y1 y B) triangle
    simpa only [Category.assoc, ad, reassoc_of% lt, secBase, d] using eqd
  · obtain ⟨w⟩ := nonempty
    exact ⟨w, Scheme.fromSpecResidueField_apply (X := P1 y B) q (t (h w))⟩


/-- Every pair in the original chart belongs to the maximal domain on the
enlarged model. On the generic fibre this follows from the old law. In the
special fibre use an étale translate and compare on the dense old locus. -/
theorem extend [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    [Smooth y] [IsDomain B] [IsDiscreteValuationRing B]
    [Module.Finite R B] [Module.FaithfullyFlat R B]
    (law : Strict y U m)
    (generic : ∀ q, (pullback.fst y y ≫ y) q ≠ IsLocalRing.closedPoint R → q ∈ U)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (.of B)) [Smooth y'] [IsSeparated y']
    (ι : SchemeHomOver (y1 y B) y') [IsOpenImmersion ι.val]
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (large : Dense (U' : Set ↥(pullback y' y')))
    (hext : ∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of B))
      (w : SchemeHomOver (t' ≫ bS R B) (U.ι ≫ pullback.fst y y ≫ y))
      (a b c : SchemeHomOver (t' ≫ bS R B) y),
    a.val = w.val ≫ U.ι ≫ pullback.fst y y → b.val = w.val ≫ U.ι ≫ pullback.snd y y →
    c.val = w.val ≫ m.val →
    ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
      w'.val ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (bS R B) a).val
        ≫ ι.val ∧
      w'.val ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (bS R B) b).val
        ≫ ι.val ∧
      w'.val ≫ m'.val = (RelativeGroupLaw.baseChangePointOfBase (bS R B) c).val ≫ ι.val)
    (hstat : ∀ (C : Type u) (_ : CommRing C) (_ : IsDomain C) (_ : IsDiscreteValuationRing C)
      (_ : Algebra B C) (_ : Module.Finite B C) (_ : Algebra.Etale B C) (_ :
        Module.FaithfullyFlat B C)
      (a : Spec (CommRingCat.of C) ⟶ Y),
    a ≫ y = bS B C ≫ bS R B →
    ∃ τ : pullback y (bS B C ≫ bS R B) ⟶ pullback y' (bS B C),
      τ ≫ pullback.snd y' (bS B C) = pullback.snd y (bS B C ≫ bS R B) ∧
      ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (bS B C ≫ bS R B)) (w : T ⟶ (U : Scheme.{u}))
        (v : T ⟶ pullback y (bS R B)),
        w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y (bS B C ≫ bS R B) ≫ a →
        w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y (bS B C ≫ bS R B) →
        v ≫ pullback.fst y (bS R B) = w ≫ m.val →
        v ≫ pullback.snd y (bS R B) = x ≫ pullback.snd y (bS B C ≫ bS R B) ≫ bS B C →
        x ≫ τ ≫ pullback.fst y' (bS B C) = v ≫ ι.val) :
    ∃ (D : (pullback y' y').Opens) (le : U' ≤ D)
      (M : SchemeHomOver (D.ι ≫ pullback.fst y' y' ≫ y') y'),
      (pullback y' y').homOfLE le ≫ M.val = m'.val ∧
      ∀ q, (pullback.fst y' y') q ∈ Set.range ι.val.base →
        (pullback.snd y' y') q ∈ Set.range ι.val.base → q ∈ D := by
  let P := pullback y' y'
  let p := pullback.fst y' y' ≫ y'
  have : IsReduced P := isReduced_of_smooth_of_isReduced p
  have : Y'.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from y']
    infer_instance
  let r : P.PartialMap Y' := ⟨U', large, m'.val⟩
  let D := r.toRationalMap.domain
  let g := r.toRationalMap.toPartialMap.hom
  have le : U' ≤ D := r.le_domain_toRationalMap
  have old : P.homOfLE le ≫ g = m'.val := r.toPartialMap_toRationalMap_restrict
  have hov : g ≫ y' = D.ι ≫ p := by
    have : IsDominant (P.homOfLE le) := Opens.isDominant_homOfLE large le
    apply ext_of_isDominant (P.homOfLE le)
    erw [← Category.assoc (P.homOfLE le) g y', old, m'.property, Scheme.homOfLE_ι_assoc]
  let j : P1 y B ⟶ P := pullback.map _ _ _ _ ι.val ι.val (𝟙 _)
    ((Category.comp_id _).trans ι.property.symm)
    ((Category.comp_id _).trans ι.property.symm)
  have jf : j ≫ pullback.fst y' y' = F ≫ ι.val := pullback.lift_fst _ _ _
  have jg : j ≫ pullback.snd y' y' = G ≫ ι.val := pullback.lift_snd _ _ _
  let A := pi1 y B ⁻¹ᵁ U
  have dense : Dense (A : Set ↥(P1 y B)) :=
    dense_of_forall_dense_fibre (F).base _ fun x =>
      dense_fibre_of_isPullback _ _ _ _ (isPullback_pi1_fst y B) x _ (law.hU₁ _)
  have agree {T : Scheme.{u}} (f : T ⟶ P1 y B) (mem : ∀ t, f t ∈ A) :
      ∃ (w : T ⟶ U) (v : T ⟶ Y1 y B) (b : T ⟶ U'),
        f ≫ F ≫ p1 y B = w ≫ U.ι ≫ pullback.fst y y ∧
        f ≫ G ≫ p1 y B = w ≫ U.ι ≫ pullback.snd y y ∧
        v ≫ p1 y B = w ≫ m.val ∧ v ≫ y1 y B = f ≫ F ≫ y1 y B ∧
        b ≫ U'.ι = f ≫ j ∧ b ≫ m'.val = v ≫ ι.val := by
    let t := f ≫ F ≫ y1 y B
    let w := IsOpenImmersion.lift U.ι (f ≫ pi1 y B)
      (by rw [Scheme.Opens.range_ι]; rintro _ ⟨a, rfl⟩; exact mem a)
    have hw : w ≫ U.ι = f ≫ pi1 y B := IsOpenImmersion.lift_fac _ _ _
    have l : f ≫ F ≫ p1 y B = w ≫ U.ι ≫ pullback.fst y y := by
      rw [reassoc_of% hw, pi1_fst]
    have h : f ≫ G ≫ p1 y B = w ≫ U.ι ≫ pullback.snd y y := by
      rw [reassoc_of% hw, pi1_snd]
    have hl : (f ≫ F ≫ p1 y B) ≫ y = t ≫ bS R B := by
      simp only [t, p1, y1, Category.assoc, pullback.condition (f := y) (g := bS R B)]
    have hr : (f ≫ G ≫ p1 y B) ≫ y = t ≫ bS R B := by
      simp only [t, p1, y1, Category.assoc, pullback.condition]
    have base : w ≫ U.ι ≫ pullback.fst y y ≫ y = t ≫ bS R B := by
      rw [l] at hl
      simpa only [Category.assoc] using hl
    have hc : (w ≫ m.val) ≫ y = t ≫ bS R B := by rw [Category.assoc, m.property, base]
    let v := pullback.lift (f := y) (g := bS R B) _ _ hc
    obtain ⟨b, left, right, prod⟩ := hext t ⟨w, base⟩ ⟨_, hl⟩ ⟨_, hr⟩ ⟨_, hc⟩ l h rfl
    refine ⟨w, v, b.val, l, h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_, prod⟩
    have factor (a : T ⟶ Y1 y B) (ha : a ≫ y1 y B = t)
        (z : T ⟶ Y) (hz : a ≫ p1 y B = z) (eq : z ≫ y = t ≫ bS R B) :
        pullback.lift (f := y) (g := bS R B) _ _ eq = a :=
      pullback.hom_ext ((pullback.lift_fst _ _ _).trans hz.symm)
        ((pullback.lift_snd _ _ _).trans ha.symm)
    apply pullback.hom_ext
    · rw [Category.assoc, left, Category.assoc f j, jf, ← Category.assoc f F ι.val]
      exact congrArg (· ≫ ι.val) (factor (f ≫ F) (Category.assoc _ _ _) _
        (Category.assoc _ _ _) hl)
    · rw [Category.assoc, right, Category.assoc f j, jg, ← Category.assoc f G ι.val]
      exact congrArg (· ≫ ι.val) (factor (f ≫ G)
        (by simp only [t, Category.assoc, pullback.condition]) _ (Category.assoc _ _ _) hr)
  refine ⟨D, le, ⟨g, hov⟩, old, ?_⟩
  intro q left right
  obtain ⟨x, rfl⟩ : q ∈ Set.range j.base := by rw [Scheme.Pullback.range_map]; exact ⟨left, right⟩
  by_cases special : (F ≫ y1 y B) x = IsLocalRing.closedPoint B
  · have : HenselianLocalRing B := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
    obtain ⟨C, _, _, _, _, _, _, _, a, T, t, u, v, f, ha, hu, hv, l, h, b, mem⟩ :=
      decomposition law x special
    obtain ⟨τ, base, compatibility⟩ := hstat C inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance a ha
    obtain ⟨V, n, same, range⟩ :=
      exists_opens_forall_range_subset_of_comp_translation_eq_of_etale
        y U m law.hU₁ law.hΦ law.hassoc B y' ι C a ha τ base compatibility
    have hx : x ∈ V := range t u v f hu hv l h b mem
    let W := V.ι ⁻¹ᵁ A
    obtain ⟨w, v', b', a₁, a₂, a₃, a₄, loc, mul⟩ :=
      agree (W.ι ≫ V.ι) (fun z => z.property)
    have match' : b' ≫ m'.val = W.ι ≫ n.val := mul.trans (same W.ι w v'
      ((Category.assoc _ _ _).symm.trans a₁) ((Category.assoc _ _ _).symm.trans a₂) a₃
      (a₄.trans (Category.assoc _ _ _))).symm
    have pV : n.val ≫ y' = (V.ι ≫ j) ≫ p := by
      unfold p
      rw [n.property, Category.assoc, ← Category.assoc j, jf,
        Category.assoc, ι.property]
    exact absorb p y' r m'.property (V.ι ≫ j) n.val pV W
      (dense.preimage V.ι.isOpenMap) b' (loc.trans (Category.assoc _ _ _)) match'
      ⟨⟨x, hx⟩, rfl⟩
  · have hx : x ∈ A := by
      change pi1 y B x ∈ U
      apply generic
      have ne := specMap_apply_ne_closedPoint (IsDiscreteValuationRing.not_a_field R) _
        (FaithfulSMul.algebraMap_injective R B) _ special
      change (pi1 y B ≫ pullback.fst y y ≫ y) x ≠ _
      rw [← Category.assoc, pi1_fst, Category.assoc, pullback.condition]
      exact ne
    obtain ⟨_, _, b, -, -, -, -, loc, -⟩ := agree A.ι (fun x => x.property)
    have mem : (A.ι ≫ j) ⟨x, hx⟩ ∈ U' := by
      rw [← loc]
      exact (b _).property
    exact le mem

end
end AbelianVarieties.NOSProofs.EtaleTranslationDomains
end

section

namespace AbelianVarieties.NOSProofs.EtaleTranslationExtensions.TranslationRefinement

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open AbelianVarieties.NOSProofs.EtaleTranslationPieces.TranslationPiece (bS Y1 y1 p1 P1)
open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement (Ctx Glued Strict)
open AbelianVarieties.NOSProofs.GluingFibreDensity.TranslationCharts (jA jA_fst jA_snd)
open IsLocalRing

universe u

noncomputable section

/-- Extend the marking on the residue field across a finite local algebra. -/
private theorem mark {A K : Type u} [CommRing A] [IsLocalRing A] [Field K] [IsAlgClosed K]
    (B : Type u) [CommRing B] [IsLocalRing B] [Algebra A B] [Module.Finite A B]
    (p : A →+* K) [IsLocalHom p] :
    ∃ q : B →+* K, IsLocalHom q ∧ q.comp (algebraMap A B) = p := by
  have : IsLocalHom (algebraMap A B) :=
    ((local_hom_tfae (algebraMap A B)).out 1 5).mpr (eq_maximalIdeal
      (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) (maximalIdeal B)))
  let : Algebra (ResidueField A) K := (ResidueField.lift p).toAlgebra
  let e : ResidueField B →ₐ[ResidueField A] K := IsAlgClosed.lift
  refine ⟨e.toRingHom.comp (residue B), ?_, RingHom.ext fun x => ?_⟩
  · infer_instance
  · exact e.commutes (residue A x)

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} {y : Y ⟶ Spec (.of R)}
    {U : (pullback y y).Opens} {m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y}
    {K : Type u} [Field K] {p : R →+* K}

/-- The law on the enlarged model itself supplies the open locus. We do
not take a rational extension when measuring progress. -/
private structure Stage (y : Y ⟶ Spec (.of R)) (U : (pullback y y).Opens)
    (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y) (p : R →+* K) where
  B : Type u
  [ringB : CommRing B]
  [dom : IsDomain B]
  [dvr : IsDiscreteValuationRing B]
  [alg : Algebra R B]
  [flat : Module.FaithfullyFlat R B]
  [finite : Module.Finite R B]
  [etale : Algebra.Etale R B]
  point : B →+* K
  [localPoint : IsLocalHom point]
  «over» : point.comp (algebraMap R B) = p
  Z : Scheme.{u}
  z : Z ⟶ Spec (.of B)
  [smooth : Smooth z]
  [sep : IsSeparated z]
  [qc : QuasiCompact z]
  i : SchemeHomOver (y1 y B) z
  [chart : IsOpenImmersion i.val]
  gen : ∀ x, z x ≠ closedPoint B → x ∈ Set.range i.val.base
  top : ∀ x, (∀ u, u ⤳ x → z u = z x → u = x) → x ∈ Set.range i.val.base
  D : (pullback z z).Opens
  n : SchemeHomOver (D.ι ≫ pullback.fst z z ≫ z) z
  law : Strict z D n
  lift : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of B))
      (w : SchemeHomOver (t ≫ bS R B) (U.ι ≫ pullback.fst y y ≫ y))
      (a b c : SchemeHomOver (t ≫ bS R B) y),
      a.val = w.val ≫ U.ι ≫ pullback.fst y y → b.val = w.val ≫ U.ι ≫ pullback.snd y y →
      c.val = w.val ≫ m.val →
      ∃ v : SchemeHomOver t (D.ι ≫ pullback.fst z z ≫ z),
        v.val ≫ D.ι ≫ pullback.fst z z = pullback.lift a.val t a.property ≫ i.val ∧
        v.val ≫ D.ι ≫ pullback.snd z z = pullback.lift b.val t b.property ≫ i.val ∧
        v.val ≫ n.val = pullback.lift c.val t c.property ≫ i.val

attribute [local instance] Stage.ringB Stage.dom Stage.dvr Stage.alg Stage.flat Stage.finite
  Stage.etale Stage.localPoint Stage.smooth Stage.sep Stage.qc Stage.chart
  Glued.sm Glued.sep Glued.qc Glued.oij
  Ctx.cR Ctx.domR Ctx.dvrR Ctx.sm Ctx.sep Ctx.qc Ctx.cR' Ctx.domR' Ctx.dvrR' Ctx.alg'
  Ctx.ff' Ctx.sm' Ctx.sep' Ctx.qc' Ctx.oi Ctx.cR'' Ctx.domR'' Ctx.dvrR'' Ctx.alg'' Ctx.ff''
  Ctx.algR'' Ctx.tower

private abbrev fibre (y : Y ⟶ Spec (.of R)) (p : R →+* K) :=
  pullback.snd y (Spec.map (CommRingCat.ofHom p))

private abbrev space (y : Y ⟶ Spec (.of R)) (p : R →+* K) :=
  pullback (fibre y p) (fibre y p)

private def pair {S X A T : Scheme.{u}} (f : X ⟶ S) (g : A ⟶ T)
    (i : X ⟶ A) (t : S ⟶ T) (h : i ≫ g = f ≫ t) : pullback f f ⟶ pullback g g :=
  pullback.map f f g g i i t h.symm h.symm

/-- The comparison on a pair is determined by its two projections. -/
private theorem pair_project {S T V X Y Z : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ T) (l : Z ⟶ V)
    (u : X ⟶ Y) (b : S ⟶ T) (hu : u ≫ g = f ≫ b)
    (i : X ⟶ Z) (c : S ⟶ V) (hi : i ≫ l = f ≫ c) (v : Y ⟶ Z) (e : u ≫ v = i)
    (z : pullback g g ⟶ pullback l l)
    (z₁ : z ≫ pullback.fst l l = pullback.fst g g ≫ v)
    (z₂ : z ≫ pullback.snd l l = pullback.snd g g ≫ v) :
    pair f g u b hu ≫ z = pair f l i c hi := by
  apply pullback.hom_ext
  · rw [Category.assoc, z₁]
    simp only [pair, pullback.map, pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc, e]
  · rw [Category.assoc, z₂]
    simp only [pair, pullback.map, pullback.lift_snd_assoc, pullback.lift_snd, Category.assoc, e]

private def Stage.geometric (E : Stage y U m p) :
    pullback y (Spec.map (CommRingCat.ofHom p)) ⟶ Y1 y E.B :=
  pullback.lift (pullback.fst _ _) (fibre y p ≫ Spec.map (CommRingCat.ofHom E.point))
    (by rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, E.over]
        exact pullback.condition)

private def Stage.test (E : Stage y U m p) : space y p ⟶ pullback E.z E.z :=
  pair (fibre y p) E.z (E.geometric ≫ E.i.val) (Spec.map (CommRingCat.ofHom E.point))
    (by rw [Category.assoc, E.i.property]; exact pullback.lift_snd _ _ _)

private def Stage.bad (E : Stage y U m p) : TopologicalSpace.Closeds ↥(space y p) :=
  ⟨(E.test ⁻¹' (E.D : Set ↥(pullback E.z E.z)))ᶜ,
    (E.D.isOpen.preimage E.test.continuous).isClosed_compl⟩

private abbrev Stage.sectionExists (E : Stage y U m p) :=
  ∃ a : Spec (.of E.B) ⟶ E.Z, a ≫ E.z = 𝟙 _

variable [IsDomain R] [IsDiscreteValuationRing R] [Smooth y] [IsSeparated y] [QuasiCompact y]

private theorem start [IsLocalHom p] (law : Strict y U m) : Nonempty (Stage y U m p) := by
  have id : bS R R = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (bS R R) := by rw [id]; infer_instance
  have full : ∀ x : Y, x ∈ Set.range (p1 y R).base := by
    intro x
    exact ⟨inv (p1 y R) x, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
  refine ⟨{ B := R, point := p, «over» := RingHom.comp_id _, Z := Y, z := y
            i := ⟨p1 y R, pullback.condition.trans
              ((congrArg (y1 y R ≫ ·) id).trans (Category.comp_id _))⟩
            gen := fun x _ => full x, top := fun x _ => full x
            D := U, n := m, law := law, lift := ?_ }⟩
  intro T t w a b c ha hb hc
  refine ⟨⟨w.val, w.property.trans (by rw [id, Category.comp_id])⟩, ?_, ?_, ?_⟩
  · exact ha.symm.trans (pullback.lift_fst _ _ _).symm
  · exact hb.symm.trans (pullback.lift_fst _ _ _).symm
  · exact hc.symm.trans (pullback.lift_fst _ _ _).symm


/-- Membership in the old law persists under the original chart of a gluing. -/
private theorem persists (C : Ctx.{u}) (G : Glued C) (x : ↥(pullback C.yp C.yp))
    (hx : x ∈ C.Up) :
    pair C.yp G.y'' G.jj.val (𝟙 _) (G.jj.property.trans (Category.comp_id _).symm) x ∈ G.U'' := by
  let j := pair C.yp G.y'' G.jj.val (𝟙 _) (G.jj.property.trans (Category.comp_id _).symm)
  obtain ⟨w, l, r, -⟩ := G.hext'' _ ⟨𝟙 _, Category.id_comp _⟩
  have e : C.Up.ι ≫ j = w.val ≫ G.U''.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, l, show j ≫ pullback.fst _ _ = _ from
        pullback.lift_fst _ _ _]
      simp only [Category.id_comp]
    · rw [Category.assoc, Category.assoc, r, show j ≫ pullback.snd _ _ = _ from
        pullback.lift_snd _ _ _]
      simp only [Category.id_comp]
  change (C.Up.ι ≫ j) ⟨x, hx⟩ ∈ G.U''
  rw [e]
  exact (w.val _).property

private def slice (E : Stage y U m p) {S : Scheme.{u}} (s : S ⟶ Spec (.of E.B))
    (a : S ⟶ Y) (h : a ≫ y = s ≫ bS R E.B) :
    pullback y (s ≫ bS R E.B) ⟶ pullback E.z E.z :=
  let v := pullback.snd y (s ≫ bS R E.B)
  let l := pullback.lift (f := y) (g := bS R E.B) a s h
  let r := pullback.lift (f := y) (g := bS R E.B) (pullback.fst _ _) (v ≫ s)
    (by rw [Category.assoc]; exact pullback.condition)
  pullback.lift (v ≫ l ≫ E.i.val) (r ≫ E.i.val)
    (by simp only [Category.assoc, E.i.property, l, r, pullback.lift_snd])

/-- Compute both coordinates after projecting the translated slice to the old model. -/
private theorem projectedSlice (C : Ctx.{u}) (ha : C.a ≫ C.y = C.t ≫ C.s')
    (u : pullback C.y (C.t ≫ C.s') ⟶ C.Y2)
    (uf : u ≫ pullback.fst C.y C.s'' = pullback.fst C.y (C.t ≫ C.s'))
    (us : u ≫ pullback.snd C.y C.s'' = pullback.snd C.y (C.t ≫ C.s')) :
    let b := pullback.snd C.y (C.t ≫ C.s')
    let h := u ≫ C.k
    (h ≫ C.jAp ≫ C.cc) ≫ pullback.fst C.y' C.y' = b ≫ pullback.lift C.a C.t ha ≫ C.ι.val ∧
    (h ≫ C.jAp ≫ C.cc) ≫ pullback.snd C.y' C.y' =
      pullback.lift (f := C.y) (g := C.s') (pullback.fst C.y (C.t ≫ C.s')) (b ≫ C.t)
        (by rw [Category.assoc]; exact pullback.condition) ≫ C.ι.val := by
  intro b h
  have hb : h ≫ C.yp = b := by
    rw [show h = u ≫ C.k from rfl, Category.assoc, Ctx.k_yp, us]
  constructor
  · rw [Category.assoc h, Category.assoc C.jAp, Ctx.cc_fst, ← Category.assoc C.jAp, jA_fst,
      Category.assoc C.yp C.ap C.π, reassoc_of% hb]
    have e : C.ap ≫ C.π = pullback.lift C.a C.t ha ≫ C.ι.val := by
      rw [Ctx.ap, Category.assoc, Ctx.k_π, ← Category.assoc]
      congr 1
      apply pullback.hom_ext
      · rw [Category.assoc, Ctx.k₁_fst, Ctx.aa_fst, pullback.lift_fst]
      · rw [Category.assoc, Ctx.k₁_snd, Ctx.aa_snd_assoc, pullback.lift_snd]
    rw [e]
  · rw [Category.assoc h, Category.assoc C.jAp, Ctx.cc_snd, ← Category.assoc C.jAp, jA_snd,
      Category.id_comp, show h = u ≫ C.k from rfl, Category.assoc, Ctx.k_π, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, Ctx.k₁_fst, pullback.lift_fst, uf]
    · rw [Category.assoc, Ctx.k₁_snd, reassoc_of% us, pullback.lift_snd]

/-- Above a closed point the two marked coordinates lift to the same geometric fibre. -/
private theorem liftClosedPair (C : Ctx.{u}) (p : C.R →+* K) (q : C.R'' →+* K) [IsLocalHom q]
    (ps : Spec.map (CommRingCat.ofHom q) ≫ C.s'' = Spec.map (CommRingCat.ofHom p))
    {W : Scheme.{u}} (b : W ⟶ Spec (.of C.R'')) (toNew : W ⟶ C.Y2)
    (toNewBase : toNew ≫ pullback.snd C.y C.s'' = b)
    (g : pullback C.y (Spec.map (CommRingCat.ofHom p)) ⟶ C.Y2)
    (gf : g ≫ pullback.fst C.y C.s'' = pullback.fst C.y (Spec.map (CommRingCat.ofHom p)))
    (gs : g ≫ pullback.snd C.y C.s'' = fibre C.y p ≫ Spec.map (CommRingCat.ofHom q))
    (H : space C.y p ⟶ pullback C.yp C.yp)
    (Hf : H ≫ pullback.fst C.yp C.yp = pullback.fst (fibre C.y p) (fibre C.y p) ≫ g ≫ C.k)
    (Hs : H ≫ pullback.snd C.yp C.yp = pullback.snd (fibre C.y p) (fibre C.y p) ≫ g ≫ C.k)
    (w : W) (closed : b w = closedPoint C.R'') :
    ((toNew ≫ C.k) ≫ C.jAp) w ∈ Set.range H := by
  let point := Spec.map (CommRingCat.ofHom q)
  let v := fibre C.y p
  let h := toNew ≫ C.k
  have hb : h ≫ C.yp = b := by
    rw [show h = toNew ≫ C.k from rfl, Category.assoc, Ctx.k_yp, toNewBase]
  have : IsLocalHom (CommRingCat.ofHom q).hom := inferInstanceAs (IsLocalHom q)
  have eq : b w = point (closedPoint K) := closed.trans
    (Spec_closedPoint (f := CommRingCat.ofHom q)).symm
  obtain ⟨ω, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := b) (g := point) w (closedPoint K) eq
  let j := pullback.fst b point
  let k := pullback.snd b point
  have jk : j ≫ b = k ≫ point := pullback.condition
  have mk (x : pullback b point ⟶ C.Y2) (hx : x ≫ pullback.snd C.y C.s'' = k ≫ point) :
      ∃ z : pullback b point ⟶ pullback C.y (Spec.map (CommRingCat.ofHom p)),
        z ≫ v = k ∧ z ≫ g = x := by
    let z := pullback.lift (f := C.y) (g := Spec.map (CommRingCat.ofHom p))
      (x ≫ pullback.fst C.y C.s'') k (by
        rw [Category.assoc, pullback.condition, reassoc_of% hx, ps])
    have base : z ≫ v = k := pullback.lift_snd _ _ _
    refine ⟨z, base, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, gf]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, gs, reassoc_of% base, hx]
  obtain ⟨l, lbase, hl⟩ := mk (k ≫ point ≫ C.aa) (by rw [Category.assoc, Category.assoc,
    Ctx.aa_snd, Category.comp_id])
  obtain ⟨r, rbase, hr⟩ := mk (j ≫ toNew) (by rw [Category.assoc, toNewBase, jk])
  let t := pullback.lift (f := v) (g := v) l r (lbase.trans rbase.symm)
  have lcoord : t ≫ H ≫ pullback.fst C.yp C.yp = j ≫ b ≫ C.ap := by
    rw [Hf, pullback.lift_fst_assoc]
    simp only [reassoc_of% hl, reassoc_of% jk, Ctx.ap]
  have rcoord : t ≫ H ≫ pullback.snd C.yp C.yp = j ≫ h := by
    rw [Hs, pullback.lift_snd_assoc, reassoc_of% hr]
  have pairEq : t ≫ H = j ≫ h ≫ C.jAp := by
    apply pullback.hom_ext
    · rw [Category.assoc, lcoord, Category.assoc, Category.assoc, jA_fst, reassoc_of% hb]
    · rw [Category.assoc, rcoord, Category.assoc, Category.assoc, jA_snd, Category.comp_id]
  refine ⟨t ω, ?_⟩
  change (t ≫ H) ω = (h ≫ C.jAp) w
  rw [pairEq, Scheme.Hom.comp_apply, hw]

/-- One enlargement. Its marked domain contains the old one. If it has
not grown then the whole translating slice already lay in the old domain. -/
private theorem step (E : Stage y U m p)
    {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra E.B B]
    [Module.Finite E.B B] [Algebra.Etale E.B B] [Module.FaithfullyFlat E.B B]
    [IsAlgClosed K] (law : Strict y U m)
    (generic : ∀ q, (pullback.fst y y ≫ y) q ≠ closedPoint R → q ∈ U)
    (a : Spec (.of B) ⟶ Y) (ha : a ≫ y = bS E.B B ≫ bS R E.B) :
    ∃ F : Stage y U m p, F.sectionExists ∧ F.bad ≤ E.bad ∧
      (E.bad ≤ F.bad →
        Set.range (slice E (bS E.B B) a ha).base ⊆ (E.D : Set ↥(pullback E.z E.z))) := by
  let : Algebra R B := ((algebraMap E.B B).comp (algebraMap R E.B)).toAlgebra
  have : IsScalarTower R E.B B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite R B := Module.Finite.trans E.B B
  have : Algebra.Etale R B := Algebra.Etale.comp R E.B B
  have : Module.FaithfullyFlat R B := Module.FaithfullyFlat.trans R E.B B
  have eqB : bS E.B B ≫ bS R E.B = bS R B := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let C : Ctx.{u} :=
    { R := R, Y := Y, y := y, U := U, m := m, hS := law, hUK := generic
      R' := E.B, Y' := E.Z, y' := E.z, ι := E.i, hgen := E.gen, hmax := E.top
      U' := E.D, m' := E.n, hS' := E.law, hext := E.lift, R'' := B, a := a, ha := ha.trans eqB }
  obtain ⟨G⟩ := C.nonempty_glued
  obtain ⟨D, le, n, old, more⟩ := C.progress G
  have : IsOpenImmersion C.k := Ctx.isOpenImmersion_k C
  have refined : Strict G.y'' D n := by
    let h := G.hS''
    obtain ⟨u, v, l, l₁, l₂, r, r₁, r₂, assoc⟩ :=
      isOpenImmersion_lift_and_forall_comp_eq_of_homOfLE_comp_eq_of_forall_dense_preimage_fibre
        G.y'' G.U'' G.m'' h.hU₁ h.hU₂ h.hΦ h.hΦ₁ h.hΦ₂ h.hΨ h.hΨ₁ h.hΨ₂ h.hassoc D le n old
    exact ⟨u, v, l, l₁, l₂, r, r₁, r₂, assoc⟩
  obtain ⟨q, loc, extendsPoint⟩ := mark B E.point
  have hov : q.comp (algebraMap R B) = p :=
    (congrArg (·.comp (algebraMap R E.B)) extendsPoint).trans E.over
  have lifting : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of B))
      (w : SchemeHomOver (t ≫ bS R B) (U.ι ≫ pullback.fst y y ≫ y))
      (u v x : SchemeHomOver (t ≫ bS R B) y),
      u.val = w.val ≫ U.ι ≫ pullback.fst y y → v.val = w.val ≫ U.ι ≫ pullback.snd y y →
      x.val = w.val ≫ m.val →
      ∃ b : SchemeHomOver t (D.ι ≫ pullback.fst G.y'' G.y'' ≫ G.y''),
        b.val ≫ D.ι ≫ pullback.fst G.y'' G.y'' = pullback.lift u.val t u.property ≫ C.k ≫ G.jj.val ∧
        b.val ≫ D.ι ≫ pullback.snd G.y'' G.y'' = pullback.lift v.val t v.property ≫ C.k ≫ G.jj.val ∧
        b.val ≫ n.val = pullback.lift x.val t x.property ≫ C.k ≫ G.jj.val := by
    intro T t w u v x hu hv hx
    obtain ⟨b, l, r, eq⟩ := C.hext₂ G t w u v x hu hv hx
    let i := (pullback G.y'' G.y'').homOfLE le
    refine ⟨⟨b.val ≫ i, by rw [Category.assoc, Scheme.homOfLE_ι_assoc, b.property]⟩, ?_⟩
    simpa only [i, Category.assoc, Scheme.homOfLE_ι_assoc, old] using And.intro l (And.intro r eq)
  let F : Stage y U m p :=
    { B := B, point := q, «over» := hov, Z := G.Y'', z := G.y''
      i := ⟨C.k ≫ G.jj.val, by rw [Category.assoc, G.jj.property, Ctx.k_yp]⟩
      gen := C.gen₂ G, top := C.max₂ G, D := D, n := n, law := refined, lift := lifting }
  let v := fibre y p
  let u := F.geometric ≫ C.k
  have ub : u ≫ C.yp = v ≫ Spec.map (CommRingCat.ofHom q) := by
    unfold u
    rw [Category.assoc, Ctx.k_yp]
    exact pullback.lift_snd _ _ _
  have proj : u ≫ C.π = E.geometric ≫ E.i.val := by
    unfold u
    rw [Category.assoc, Ctx.k_π, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, Ctx.k₁_fst]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, Ctx.k₁_snd, ← Category.assoc]
      change (F.geometric ≫ pullback.snd _ _) ≫ bS E.B B = _
      have point : Spec.map (CommRingCat.ofHom q) ≫ bS E.B B =
          Spec.map (CommRingCat.ofHom E.point) := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, extendsPoint]
      rw [show F.geometric ≫ pullback.snd _ _ = v ≫ Spec.map (CommRingCat.ofHom q) from
        pullback.lift_snd _ _ _, Category.assoc, point]
      exact (pullback.lift_snd _ _ _).symm
  let H := pair v C.yp u (Spec.map (CommRingCat.ofHom q)) ub
  let J := pair C.yp G.y'' G.jj.val (𝟙 _) (G.jj.property.trans (Category.comp_id _).symm)
  have back : H ≫ C.cc = E.test :=
    pair_project v C.yp E.z u _ ub (E.geometric ≫ E.i.val)
      (Spec.map (CommRingCat.ofHom E.point)) _ C.π proj C.cc C.cc_fst C.cc_snd
  have forward : H ≫ J = F.test :=
    pair_project v C.yp F.z u _ ub (F.geometric ≫ F.i.val)
      (Spec.map (CommRingCat.ofHom F.point)) _ G.jj.val (Category.assoc F.geometric C.k G.jj.val)
      J (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have remains (x : space y p) (hx : E.test x ∈ E.D) : F.test x ∈ D := by
    rw [← forward, Scheme.Hom.comp_apply]
    apply le
    apply persists C G
    change C.cc (H x) ∈ E.D
    rw [← Scheme.Hom.comp_apply, back]
    exact hx
  refine ⟨F, ⟨C.ap ≫ G.jj.val, by rw [Category.assoc, G.jj.property, Ctx.ap_yp]⟩,
    fun x hx h => hx (remains x h), ?_⟩
  intro stable
  let b := pullback.snd y (C.t ≫ C.s')
  let toNew : pullback y (C.t ≫ C.s') ⟶ C.Y2 :=
    pullback.lift (pullback.fst _ _) b (by rw [← C.t_s']; exact pullback.condition)
  have toNewBase : toNew ≫ pullback.snd y C.s'' = b := pullback.lift_snd _ _ _
  let h := toNew ≫ C.k
  have hb : h ≫ C.yp = b := by
    rw [show h = toNew ≫ C.k from rfl, Category.assoc, Ctx.k_yp, toNewBase]
  have equal : slice E C.t a ha = h ≫ C.jAp ≫ C.cc := by
    obtain ⟨l, r⟩ := projectedSlice C ha toNew (pullback.lift_fst _ _ _) toNewBase
    exact pullback.hom_ext ((pullback.lift_fst _ _ _).trans l.symm)
      ((pullback.lift_snd _ _ _).trans r.symm)
  rintro _ ⟨w, rfl⟩
  rw [equal, Scheme.Hom.comp_apply]
  by_cases closed : b w = closedPoint B
  swap
  · apply C.mem_W₀_of_ne
    rwa [← Scheme.Hom.comp_apply, hb]
  have ps : Spec.map (CommRingCat.ofHom q) ≫ C.s'' = Spec.map (CommRingCat.ofHom p) := by
    change Spec.map (CommRingCat.ofHom q) ≫ bS R B = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hov]
  obtain ⟨x, hx⟩ := liftClosedPair C p q ps b toNew toNewBase F.geometric
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) H
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) w closed
  have cover : Set.range (h ≫ C.jAp ≫ J) ⊆ (D : Set ↥(pullback G.y'' G.y'')) := by
    refine more C.aa C.aa_fst C.aa_snd toNew _ ?_ ?_
    · rw [Category.assoc h, Category.assoc C.jAp,
        show J ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _,
        ← Category.assoc C.jAp, jA_fst, Category.assoc C.yp, reassoc_of% hb,
        reassoc_of% toNewBase, Ctx.ap, Category.assoc]
    · rw [Category.assoc h, Category.assoc C.jAp,
        show J ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
        ← Category.assoc C.jAp, jA_snd, Category.id_comp]
      exact Category.assoc _ _ _
  have gained : F.test x ∈ D := by
    rw [← forward, Scheme.Hom.comp_apply, hx]
    exact cover ⟨w, rfl⟩
  have initial : E.test x ∈ E.D := by
    by_contra miss
    exact stable (show x ∈ E.bad from miss) gained
  rw [← back, Scheme.Hom.comp_apply, hx] at initial
  exact initial

private theorem stationary [HenselianLocalRing R] [IsAlgClosed K] [IsLocalHom p]
    (law : Strict y U m)
    (generic : ∀ q, (pullback.fst y y ≫ y) q ≠ closedPoint R → q ∈ U)
    (special : ∃ x, y x = closedPoint R) :
    ∃ E : Stage y U m p, E.sectionExists ∧
      ∀ (B : Type u) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra E.B B]
      [Module.Finite E.B B] [Algebra.Etale E.B B] [Module.FaithfullyFlat E.B B]
      (a : Spec (.of B) ⟶ Y) (ha : a ≫ y = bS E.B B ≫ bS R E.B),
      Set.range (slice E (bS E.B B) a ha).base ⊆ (E.D : Set ↥(pullback E.z E.z)) := by
  have nonempty : ∃ E : Stage y U m p, E.sectionExists := by
    obtain ⟨E⟩ := start (p := p) law
    have : HenselianLocalRing E.B := HenselianLocalRing.of_moduleFinite_of_isLocalRing (R := R)
    obtain ⟨x, hx⟩ := special
    have localMap : IsLocalHom (algebraMap R E.B) :=
      ((local_hom_tfae (algebraMap R E.B)).out 1 5).mpr (eq_maximalIdeal
        (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) (maximalIdeal E.B)))
    have : IsLocalHom (CommRingCat.ofHom (algebraMap R E.B)).hom := localMap
    obtain ⟨u, -, hu⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := y) (g := bS R E.B) x (closedPoint E.B)
      (hx.trans (Spec_closedPoint (f := CommRingCat.ofHom (algebraMap R E.B))).symm)
    obtain ⟨B, _, _, _, _, _, _, _, _, _, a, -, base, -⟩ :=
      Smooth.exists_finite_etale_dvr_specMap_comp_eq_apply_closedPoint_mem_of_henselianLocalRing
        (y1 y E.B) ⊤ u hu trivial
    obtain ⟨F, sec, -⟩ := step E law generic (a ≫ p1 y E.B)
      (by rw [Category.assoc, pullback.condition, reassoc_of% base])
    exact ⟨F, sec⟩
  let f := pullback.fst (fibre y p) (fibre y p) ≫ fibre y p
  have : CompactSpace ↥(space y p) := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian (space y p) := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian (space y p) := {}
  obtain ⟨E, hE⟩ := nonempty
  obtain ⟨_, ⟨L, sec, rfl⟩, minimal⟩ :=
    (wellFounded_lt (α := TopologicalSpace.Closeds ↥(space y p))).has_min
      {Z | ∃ F : Stage y U m p, F.sectionExists ∧ F.bad = Z} ⟨_, E, hE, rfl⟩
  refine ⟨L, sec, ?_⟩
  intro B _ _ _ _ _ _ _ a ha
  obtain ⟨F, hF, le, total⟩ := step L law generic a ha
  apply total
  by_contra h
  exact minimal F.bad ⟨F, hF, rfl⟩ (lt_of_le_not_ge le h)

omit [IsDomain R] [IsDiscreteValuationRing R] [Smooth y] [IsSeparated y] [QuasiCompact y] in
private theorem translate (E : Stage y U m p)
    {S : Scheme.{u}} (s : S ⟶ Spec (.of E.B)) (a : S ⟶ Y)
    (h : a ≫ y = s ≫ bS R E.B)
    (all : Set.range (slice E s a h).base ⊆ (E.D : Set ↥(pullback E.z E.z))) :
    ∃ τ : pullback y (s ≫ bS R E.B) ⟶ pullback E.z s,
      τ ≫ pullback.snd E.z s = pullback.snd y (s ≫ bS R E.B) ∧
      ∀ {T : Scheme.{u}} (x : T ⟶ pullback y (s ≫ bS R E.B)) (w : T ⟶ U) (v : T ⟶ Y1 y E.B),
        w ≫ U.ι ≫ pullback.fst y y = x ≫ pullback.snd y (s ≫ bS R E.B) ≫ a →
        w ≫ U.ι ≫ pullback.snd y y = x ≫ pullback.fst y (s ≫ bS R E.B) →
        v ≫ p1 y E.B = w ≫ m.val →
        v ≫ y1 y E.B = x ≫ pullback.snd y (s ≫ bS R E.B) ≫ s →
        x ≫ τ ≫ pullback.fst E.z s = v ≫ E.i.val := by
  let f := slice E s a h
  let l := IsOpenImmersion.lift E.D.ι f (by rw [Scheme.Opens.range_ι]; exact all)
  have hl : l ≫ E.D.ι = f := IsOpenImmersion.lift_fac _ _ _
  let t := pullback.snd y (s ≫ bS R E.B)
  have hov : (l ≫ E.n.val) ≫ E.z = t ≫ s := by
    rw [Category.assoc, E.n.property, reassoc_of% hl]
    simp only [t, f, slice, pullback.lift_fst_assoc, Category.assoc,
      E.i.property, pullback.lift_snd]
  refine ⟨pullback.lift _ _ hov, pullback.lift_snd _ _ _, ?_⟩
  intro T x w v left right prod base
  have hw : w ≫ U.ι ≫ pullback.fst y y ≫ y = (x ≫ t ≫ s) ≫ bS R E.B := by
    simpa only [Category.assoc, h] using congrArg (· ≫ y) left
  have hr : (x ≫ pullback.fst y (s ≫ bS R E.B)) ≫ y = (x ≫ t ≫ s) ≫ bS R E.B := by
    simp only [t, Category.assoc, pullback.condition]
  have hp : (w ≫ m.val) ≫ y = (x ≫ t ≫ s) ≫ bS R E.B := by rw [Category.assoc, m.property, hw]
  obtain ⟨u, hu, hv, val⟩ := E.lift (x ≫ t ≫ s) ⟨w, hw⟩
    ⟨x ≫ t ≫ a, by simp only [Category.assoc, h]⟩ ⟨_, hr⟩ ⟨_, hp⟩ left.symm right.symm rfl
  have eq : x ≫ l = u.val := by
    rw [← cancel_mono E.D.ι, Category.assoc, hl]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hu]
      simp only [f, slice, pullback.lift_fst]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp only [t, Category.assoc, pullback.lift_fst, pullback.lift_snd]
    · rw [Category.assoc, Category.assoc, hv]
      simp only [f, slice, pullback.lift_snd]
      rw [← Category.assoc]
      congr 1
      apply pullback.hom_ext <;> simp only [t, Category.assoc, pullback.lift_fst, pullback.lift_snd]
  rw [pullback.lift_fst, ← Category.assoc, eq, val]
  congr 1
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans prod.symm
  · exact (pullback.lift_snd _ _ _).trans base.symm

end

end AbelianVarieties.NOSProofs.EtaleTranslationExtensions.TranslationRefinement
end

section
namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.MultiplicationExtension.Extension (exists_fibMax)
open AbelianVarieties.NOSProofs.EtaleTranslationExtensions.TranslationRefinement
open AbelianVarieties.NOSProofs.TranslationEnlargement.Enlargement (Strict)

attribute [local instance] Stage.ringB Stage.dom Stage.dvr Stage.alg Stage.flat Stage.finite
  Stage.etale Stage.localPoint Stage.smooth Stage.sep Stage.qc Stage.chart

open NeronModelInfra renaming
 exists_forall_dense_preimage_fibre_comp_eq_comp_of_forall_dense_preimage_fibre_of_relativeGroupLaw
 → restrictMultiplication

universe u

/-- A witness to a product relation survives any enlargement of the
law domain which agrees on the smaller open. -/
private theorem extendProductWitness {S Y T : Scheme.{u}} (y : Y ⟶ S) {t : T ⟶ S}
    {U D : (pullback y y).Opens} (le : U ≤ D)
    {m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y}
    {M : SchemeHomOver (D.ι ≫ pullback.fst y y ≫ y) y}
    (eq : (pullback y y).homOfLE le ≫ M.val = m.val)
    (a b c : T ⟶ Y)
    (w : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y))
    (ha : w.val ≫ U.ι ≫ pullback.fst y y = a)
    (hb : w.val ≫ U.ι ≫ pullback.snd y y = b)
    (hc : w.val ≫ m.val = c) :
    ∃ v : SchemeHomOver t (D.ι ≫ pullback.fst y y ≫ y),
      v.val ≫ D.ι ≫ pullback.fst y y = a ∧ v.val ≫ D.ι ≫ pullback.snd y y = b ∧
      v.val ≫ M.val = c := by
  let j : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) (D.ι ≫ pullback.fst y y ≫ y) :=
    ⟨(pullback y y).homOfLE le, by rw [Scheme.homOfLE_ι_assoc]⟩
  refine ⟨NeronModelInfra.schemeHomOverComp w j, ?_⟩
  simpa only [NeronModelInfra.schemeHomOverComp_coe, j, Category.assoc,
    Scheme.homOfLE_ι_assoc, eq] using And.intro ha (And.intro hb hc)

/-- Restrict to the given open model, enlarge it after étale base change,
and extend the law without losing any witnessed product. -/
theorem exists_etale_translation_cover
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hXk : ∃ x : X, f.base x = IsLocalRing.closedPoint R)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (_hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p
      ∈ W)
    (_hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ W)
    (hmK : (NeronModelInfra.schemeHomOverComp
        (genericFibreRestrict R K f (W.ι ≫ pullback.fst f f ≫ f) m) e).val =
      pullback.map (W.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
          (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) W.ι (𝟙 _) (𝟙 _)
          (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
        (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f) ⟨pullback.fst f f, rfl⟩) e)
          (NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst f f ≫ f)
              ⟨pullback.snd f f, pullback.condition.symm⟩) e)).val)
    (hΦ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
        ((Category.assoc _ _ _).trans m.property.symm)))
    (_hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
        ((Category.assoc _ _ _).trans m.property.symm)).base)
    (hΨ : IsOpenImmersion
      (pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
        (m.property.trans (by rw [Category.assoc, pullback.condition]))))
    (_hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R
        → y = p) →
      p ∈ Set.range (pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
        (m.property.trans (by rw [Category.assoc, pullback.condition]))).base)
    (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W)
    (_hX'₁ : ∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X')
    (hX'₂ : ∀ x : X, f.base x = IsLocalRing.closedPoint R →
      (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X')
    (hU₁ : ∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q
      ∈ U)
    (hU₂ : ∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd
      f f).base q ∈ X' ∧
      m.val.base ⟨q, hUW hq⟩ ∈ X')
    (hU₃ : ∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base ''
              {w | W.ι.base w ∈
              U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} →
          ↑(pullback f f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
            (m.property.trans (by rw [Category.assoc, pullback.condition]))).base ''
              {w | W.ι.base w ∈
              U}))) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (_ :
      Algebra R R')
      (_ : Module.Finite R R') (_ : Algebra.Etale R R') (_ : Module.FaithfullyFlat R R')
      (Y' : Scheme.{u}) (y' : Y' ⟶ Spec (CommRingCat.of R'))
      (ι : SchemeHomOver (pullback.snd (X'.ι ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap R
        R')))) y')
      (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y'),
      Smooth y' ∧ IsSeparated y' ∧ LocallyOfFiniteType y' ∧ QuasiCompact y' ∧
      IsOpenImmersion ι.val ∧
      (∀ p : Y', y'.base p ≠ IsLocalRing.closedPoint R' → p ∈ Set.range ι.val.base) ∧
      (∀ p : Y', (∀ p' : Y', p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.val.base) ∧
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
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R'))
          (u v p q : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y')),
        u.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ U'.ι ≫ pullback.fst y' y' →
        p.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ m'.val →
        p.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ U'.ι ≫ pullback.snd y' y' →
        q.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ U'.ι ≫ pullback.fst y' y' →
        q.val ≫ U'.ι ≫ pullback.snd y' y' = v.val ≫ m'.val →
        p.val ≫ m'.val = q.val ≫ m'.val) ∧
      (∀ {T : Scheme.{u}} (t' : T ⟶ Spec (CommRingCat.of R'))
          (w : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (U.ι ≫
            pullback.fst f f ≫ f))
          (a b c : SchemeHomOver (t' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R R')))) (X'.ι ≫
            f)),
        a.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.fst f f →
        b.val ≫ X'.ι = w.val ≫ U.ι ≫ pullback.snd f f →
        c.val ≫ X'.ι = w.val ≫ (pullback f f).homOfLE hUW ≫ m.val →
        ∃ w' : SchemeHomOver t' (U'.ι ≫ pullback.fst y' y' ≫ y'),
          w'.val ≫ U'.ι ≫ pullback.fst y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) a).val ≫ ι.val ∧
          w'.val ≫ U'.ι ≫ pullback.snd y' y' = (RelativeGroupLaw.baseChangePointOfBase (Spec.map
            (CommRingCat.ofHom (algebraMap R R'))) b).val ≫ ι.val ∧
          w'.val ≫ m'.val = (RelativeGroupLaw.baseChangePointOfBase (Spec.map (CommRingCat.ofHom
            (algebraMap R R'))) c).val ≫ ι.val) ∧
      (∃ a' : Spec (CommRingCat.of R') ⟶ Y', a' ≫ y' = 𝟙 _) ∧
      (∀ q : ↑(pullback y' y'), (pullback.fst y' y').base q ∈ Set.range ι.val.base →
        (pullback.snd y' y').base q ∈ Set.range ι.val.base → q ∈ U') := by
  let y := X'.ι ≫ f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNoetherian X := {}
  have : CompactSpace (X' : Scheme.{u}) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (X' : Set X))
  have : QuasiCompact y := quasiCompact_of_compactSpace y
  have special : ∃ x : (X' : Scheme.{u}), y x = IsLocalRing.closedPoint R := by
    obtain ⟨x, hx, maximal⟩ := exists_fibMax f (IsLocalRing.closedPoint R) hXk
    exact ⟨⟨x, hX'₂ x hx fun z hz he => maximal z hz (he.trans hx.symm)⟩, hx⟩
  obtain ⟨V, n, d₁, d₂, left, l₁, l₂, right, r₁, r₂, assoc, whole, restrict⟩ :=
    restrictMultiplication K LXK f e W m hmK hΦ hΨ X' U hUW hU₁ hU₂ hU₃
  have law : Strict y V n := ⟨d₁, d₂, left, l₁, l₂, right, r₁, r₂, assoc⟩
  let k := IsLocalRing.ResidueField R
  let p := (algebraMap k (AlgebraicClosure k)).comp (IsLocalRing.residue R)
  have : IsLocalHom p := inferInstance
  obtain ⟨L, sec, fixed⟩ := stationary (p := p) law whole special
  let z := L.z
  let B := L.B
  let i := L.i
  let D := L.D
  let h := L.n
  have large : Dense (D : Set ↥(pullback z z)) :=
    AbelianVarieties.NOSProofs.GraphClosureRigidity.GraphClosure.dense_of_forall_dense_fibre
      (pullback.fst z z).base _ L.law.hU₁
  obtain ⟨E, le, M, agreement, square⟩ :=
    AbelianVarieties.NOSProofs.EtaleTranslationDomains.extend law whole z i D h large L.lift
      (fun C _ _ _ _ _ _ _ a ha => translate L _ a ha (fixed C a ha))
  obtain ⟨e₁, e₂, l, a₁, a₂, r, b₁, b₂, assocE⟩ :=
    isOpenImmersion_lift_and_forall_comp_eq_of_homOfLE_comp_eq_of_forall_dense_preimage_fibre
      z D h L.law.hU₁ L.law.hU₂ L.law.hΦ L.law.hΦ₁ L.law.hΦ₂ L.law.hΨ L.law.hΨ₁ L.law.hΨ₂
      L.law.hassoc E le M agreement
  refine ⟨B, L.ringB, L.dom, L.dvr, L.alg, L.finite, L.etale, L.flat, L.Z, z, i, E, M,
    L.smooth, L.sep, inferInstance, L.qc, L.chart, L.gen, L.top, e₁, e₂, l, a₁, a₂, r, b₁, b₂,
    assocE, ?_, sec, square⟩
  intro T t w a b c ha hb hc
  obtain ⟨v, va, vb, vc⟩ := restrict w.val a.val b.val ha hb
  let u : SchemeHomOver (t ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (V.ι ≫ pullback.fst y y ≫ y) :=
    ⟨v, by
      have arrow : (v ≫ V.ι ≫ pullback.fst y y) ≫ y = _ :=
        (congrArg (· ≫ y) va).trans a.property
      simpa only [Category.assoc] using arrow⟩
  have product : c.val = u.val ≫ n.val := by
    apply (cancel_mono X'.ι).mp
    exact hc.trans ((Category.assoc v n.val X'.ι).trans vc).symm
  obtain ⟨q, q₁, q₂, q₃⟩ := L.lift t u a b c va.symm vb.symm product
  exact extendProductWitness z le (m := h) (M := M) agreement _ _ _ q q₁ q₂ q₃

end NeronModelInfra
end
