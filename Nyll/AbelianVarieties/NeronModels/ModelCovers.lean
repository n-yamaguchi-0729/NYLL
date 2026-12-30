/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.Sober
public import Nyll.SchemeTheory.LocalGeometry.DVRStalks
public import Nyll.AbelianVarieties.NeronModels.Endomorphisms
public import Nyll.AbelianVarieties.NeronModels.OpenExtensions
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.Gluing.OpenSubschemes
public import Nyll.SchemeTheory.LocalGeometry.Points
import Nyll.SchemeTheory.Divisors.EtaleIrreducibleComponents
import Nyll.SchemeTheory.LocalGeometry.PuncturedDVR
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.Topology.Sober.Generization
public import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
public import Nyll.SchemeTheory.LocalGeometry.SmoothDVRStalk

/-!
# Separated models from a common generic fibre

The wide span of generic-fibre inclusions supplies an open cover. A pair
of distinct charts contributes a closed diagonal precisely when their
generic graph is closed in the product. Remove its special boundary by
shrinking the charts away from the projected obstruction loci.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra Topology
open scoped AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication
  (range_specGenericFibreInclusion)

universe u

namespace NeronModelInfra

namespace ModelCharts

open WideSpanGlue

section Wide

variable {I : Type u} [Nonempty I] {W S : Scheme.{u}} (Y : I → Scheme.{u})
    (c : ∀ i, W ⟶ Y i) [∀ i, IsOpenImmersion (c i)]

omit [Nonempty I] in
private theorem intersection {i j : I} (ne : i ≠ j) :
    IsPullback (c i) (c j) (ι Y c i) (ι Y c j) := by
  refine (IsOpenImmersion.isPullback (c j) (c i) (ι Y c j) (ι Y c i)
    (glue_condition Y c i j) ?_).flip
  have inside : Set.range (ι Y c i) ∩ Set.range (ι Y c j) = (ι Y c i) '' Set.range (c i) :=
    (chart_intersection Y c ne).trans (Set.range_comp (ι Y c i) (c i))
  ext y
  constructor
  · intro h
    have hy : ι Y c i y ∈ Set.range (ι Y c i) ∩ Set.range (ι Y c j) := ⟨⟨y, rfl⟩, h⟩
    rw [inside] at hy
    obtain ⟨z, hz, eq⟩ := hy
    exact (ι Y c i).isOpenEmbedding.injective eq ▸ hz
  · rintro ⟨x, rfl⟩
    exact ⟨c j x, congrArg (fun f : W ⟶ glued Y c => f x) (glue_condition Y c j i)⟩

/-- The diagonal is checked on all pairs of leaves. Distinct leaves
intersect in the initial object of the wide span. -/
private theorem separated (g : glued Y c ⟶ S) (sep : ∀ i, IsSeparated (ι Y c i ≫ g))
    (closed : ∀ i j, i ≠ j → ∀ h : c i ≫ ι Y c i ≫ g = c j ≫ ι Y c j ≫ g,
      IsClosedImmersion (pullback.lift (f := ι Y c i ≫ g) (g := ι Y c j ≫ g) (c i) (c j) h)) :
    IsSeparated g := by
  let C := chartCover Y c
  have leaf (i j : I) : IsClosedImmersion (pullback.mapDesc (ι Y c i) (ι Y c j) g) := by
    by_cases eq : i = j
    · subst j
      let u := ι Y c i
      have : IsSeparated (u ≫ g) := sep i
      have factor : pullback.mapDesc u u g = pullback.fst u u ≫ pullback.diagonal (u ≫ g) := by
        apply pullback.hom_ext
        · simp only [pullback.mapDesc, pullback.map, pullback.lift_fst, Category.comp_id,
            Category.assoc, pullback.diagonal_fst]
        · simp only [pullback.mapDesc, pullback.map, pullback.lift_snd, Category.comp_id,
            Category.assoc, pullback.diagonal_snd, fst_eq_snd_of_mono_eq u]
      change IsClosedImmersion (pullback.mapDesc u u g)
      rw [factor]
      infer_instance
    · let H := intersection Y c eq
      rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
        H.isoPullback.hom]
      have w : c i ≫ ι Y c i ≫ g = c j ≫ ι Y c j ≫ g := by
        rw [← Category.assoc, H.w, Category.assoc]
      have e : H.isoPullback.hom ≫ pullback.mapDesc (ι Y c i) (ι Y c j) g =
          pullback.lift (f := ι Y c i ≫ g) (g := ι Y c j ≫ g) (c i) (c j) w := by
        apply pullback.hom_ext
        · simp only [pullback.mapDesc, pullback.map, Category.assoc, pullback.lift_fst,
            Category.comp_id, IsPullback.isoPullback_hom_fst]
        · simp only [pullback.mapDesc, pullback.map, Category.assoc, pullback.lift_snd,
            Category.comp_id, IsPullback.isoPullback_hom_snd]
      rw [e]
      exact closed i j eq w
  constructor
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Scheme.Pullback.openCoverOfLeftRight C C g g) ?_
  rintro ⟨i, j⟩
  have k := pullback_map_diagonal_isPullback (C.f i) (C.f j) g
  change IsClosedImmersion (pullback.snd (pullback.diagonal g)
    (pullback.map (C.f i ≫ g) (C.f j ≫ g) g g (C.f i) (C.f j) (𝟙 S)
      (Category.comp_id _) (Category.comp_id _)))
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) k.isoPullback.hom,
    k.isoPullback_hom_snd]
  exact leaf i j

end Wide

section Base

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
  {A X : Scheme.{u}}
  {t : X ⟶ Spec (.of K)}

private theorem finite_open (p : A ⟶ Spec (.of R))
    (h : Smooth p ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p) (U : A.Opens) :
    Smooth (U.ι ≫ p) ∧ IsSeparated (U.ι ≫ p) ∧ LocallyOfFiniteType (U.ι ≫ p) ∧
      QuasiCompact (U.ι ≫ p) := by
  obtain ⟨sm, sep, ft, qc⟩ := h
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian A := {}
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (U : Set A))
  exact ⟨inferInstance, inferInstance, inferInstance, quasiCompact_of_compactSpace _⟩

/-- Every leaf of this wide span already contains the entire generic fibre. -/
private theorem shared_generic {I : Type u} [Nonempty I] (Y : I → Scheme.{u})
    (p : ∀ i, Y i ⟶ Spec (.of R))
    (e : ∀ i, SchemeHomOver (pullback.snd (p i) (specGenericFibreInclusion R K)) t)
    (c : ∀ i, X ⟶ Y i) [∀ i, IsOpenImmersion (c i)]
    (hc : ∀ i, (e i).val ≫ c i = pullback.fst (p i) (specGenericFibreInclusion R K))
    (base : glued Y c ⟶ Spec (.of R)) (fac : ∀ i, ι Y c i ≫ base = p i) (i : I) :
    IsIso (genericFibreRestrict R K base (p i) ⟨ι Y c i, fac i⟩).val := by
  let j : SchemeHomOver (p i) base := ⟨ι Y c i, fac i⟩
  have : IsOpenImmersion j.val := inferInstanceAs (IsOpenImmersion (ι Y c i))
  apply isIso_genericFibreRestrict_of_covers_generic K j
  intro x hx
  obtain ⟨l, y, rfl⟩ := ι_jointly_surjective Y c x
  have overBase : y ∈ Set.range (pullback.fst (p l) (specGenericFibreInclusion R K)) := by
    rw [Scheme.Pullback.range_fst, range_specGenericFibreInclusion R K]
    change p l y ≠ IsLocalRing.closedPoint R
    rw [← fac l]
    exact hx
  obtain ⟨z, rfl⟩ := overBase
  refine ⟨c i ((e l).val z), ?_⟩
  exact congrArg (fun a : pullback (p l) (specGenericFibreInclusion R K) ⟶ glued Y c => a z)
    (show (e l).val ≫ c i ≫ ι Y c i =
      pullback.fst (p l) (specGenericFibreInclusion R K) ≫ ι Y c l by
        rw [glue_condition Y c i l, ← Category.assoc, hc l])

end Base

end ModelCharts

open ModelCharts WideSpanGlue in
theorem exists_model_openCover_of_forall_isClosedImmersion_pullback_lift
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
      IsIso (e i).val)
    (hdiag : ∀ i j, i ≠ j → ∀ δ : pullback (e i).val (e j).val ⟶ pullback (f i) (f j),
      δ ≫ pullback.fst (f i) (f j) = pullback.fst (e i).val (e j).val ≫ pullback.fst (f i)
        (specGenericFibreInclusion R K) →
      δ ≫ pullback.snd (f i) (f j) = pullback.snd (e i).val (e j).val ≫ pullback.fst (f j)
        (specGenericFibreInclusion R K) →
      IsClosedImmersion δ) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (j : ∀ i, SchemeHomOver (f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.val ∧
      (∀ i, IsOpenImmersion (j i).val) ∧
      (∀ i, (genericFibreRestrict R K g (f i) (j i)).val ≫ eX.val = (e i).val) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).val.base) := by
  let η := specGenericFibreInclusion R K
  have : ∀ i, IsIso (e i).val := he
  let c (i : ι) := inv (e i).val ≫ pullback.fst (f i) η
  have ec (i : ι) : (e i).val ≫ c i = pullback.fst (f i) η := IsIso.hom_inv_id_assoc _ _
  have : ∀ i, IsOpenImmersion (c i) := fun i => by unfold c; infer_instance
  have agree (i : ι) : c i ≫ f i = gK ≫ η := by
    rw [← cancel_epi (e i).val, ← Category.assoc, ec, pullback.condition, ← Category.assoc,
      (e i).property]
  let g := WideSpanGlue.desc Y c f (gK ≫ η) agree
  have fac (i : ι) : WideSpanGlue.ι Y c i ≫ g = f i := ι_desc Y c f _ agree i
  let j (i : ι) : SchemeHomOver (f i) g := ⟨WideSpanGlue.ι Y c i, fac i⟩
  let r (i : ι) := genericFibreRestrict R K g (f i) (j i)
  have rIso (i : ι) : IsIso (r i).val := shared_generic Y f e c ec g fac i
  obtain ⟨i⟩ := ‹Nonempty ι›
  let result : SchemeHomOver (pullback.snd g η) gK :=
    ⟨inv (r i).val ≫ (e i).val, by
      rw [Category.assoc, (e i).property, IsIso.inv_comp_eq]
      exact (r i).property.symm⟩
  have smooth : Smooth g := by
    have : IsZariskiLocalAtSource @Smooth.{u} :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    apply IsZariskiLocalAtSource.of_openCover (P := @Smooth) (chartCover Y c)
    intro l
    change ι at l
    change Smooth (WideSpanGlue.ι Y c l ≫ g)
    rw [fac]
    exact (hf l).1
  refine ⟨_, g, result, j, smooth, ?_, inferInstance, ?_, ?_, fun l => ?_, ?_,
    ι_jointly_surjective Y c⟩
  · apply separated Y c g (fun l => by rw [fac]; exact (hf l).2.1)
    intro a b ne
    rw [fac, fac]
    intro h
    let u := pullback.fst (e a).val (e b).val ≫ (e a).val
    let v := pullback.lift (f := f a) (g := f b) (c a) (c b) h
    apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) u v).mp
    apply hdiag a b ne
    · unfold u v
      rw [Category.assoc, pullback.lift_fst, Category.assoc, ec]
    · unfold u v
      rw [Category.assoc, pullback.lift_snd, pullback.condition, Category.assoc, ec]
  · have : CompactSpace (glued Y c) := by
      rw [← isCompact_univ_iff]
      have union : (Set.univ : Set (glued Y c)) = ⋃ l, Set.range (WideSpanGlue.ι Y c l) :=
        Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (ι_jointly_surjective Y c x)) |>.symm
      rw [union]
      exact isCompact_iUnion fun l => by
        have : QuasiCompact (f l) := (hf l).2.2.2
        have : CompactSpace (Y l) := QuasiCompact.compactSpace_of_compactSpace (f l)
        exact isCompact_range (WideSpanGlue.ι Y c l).continuous
    exact quasiCompact_of_compactSpace g
  · change IsIso (inv (r i).val ≫ (e i).val)
    infer_instance
  · exact inferInstanceAs (IsOpenImmersion (WideSpanGlue.ι Y c l))
  · intro l
    have eq : inv (e l).val ≫ (r l).val = inv (e i).val ≫ (r i).val := by
      apply (cancel_mono (pullback.fst g η)).mp
      unfold r
      rw [Category.assoc, Category.assoc, genericFibreRestrict_coe_comp_fst,
        genericFibreRestrict_coe_comp_fst, ← Category.assoc, ← Category.assoc]
      exact glue_condition Y c l i
    change (r l).val ≫ inv (r i).val ≫ (e i).val = (e l).val
    have factor : (r l).val = (e l).val ≫ inv (e i).val ≫ (r i).val :=
      (IsIso.hom_inv_id_assoc (e l).val (r l).val).symm.trans
        (congrArg ((e l).val ≫ ·) eq)
    rw [factor, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
      IsIso.inv_hom_id, Category.comp_id]

end NeronModelInfra

/-- Each point of the closed fibre belongs to the clopen component of
a unique generic point. Deleting the other components in the total
space leaves the entire generic fibre untouched. -/
theorem
    _root_.NeronModelInfra.finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (CommRingCat.of R)) [Smooth f] [LocallyOfFiniteType f]
      [QuasiCompact f] :
    Set.Finite {ξ : Y | f.base ξ = IsLocalRing.closedPoint R ∧
        ∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ} ∧
    (∀ y : Y, f.base y = IsLocalRing.closedPoint R →
      ∃! ξ : Y, (f.base ξ = IsLocalRing.closedPoint R ∧
        (∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ)) ∧ ξ ⤳ y) ∧
    (∀ ξ : Y, f.base ξ = IsLocalRing.closedPoint R →
      (∀ y' : Y, y' ⤳ ξ → f.base y' = IsLocalRing.closedPoint R → y' = ξ) →
      ∃ V : Y.Opens, ξ ∈ V ∧ (∀ y' : Y, f.base y' ≠ IsLocalRing.closedPoint R → y' ∈ V) ∧
        (∀ y' : Y, y' ∈ V → f.base y' = IsLocalRing.closedPoint R → ξ ⤳ y') ∧
        (∀ y' : Y, f.base y' = IsLocalRing.closedPoint R → ξ ⤳ y' → y' ∈ V)) :=
by
  let s : Spec (.of R) := IsLocalRing.closedPoint R
  let F := f.fiber s
  let e : F ⟶ Y := f.fiberι s
  let g := f.fiberToSpecResidueField s
  have hg : Smooth g := inferInstanceAs
    (Smooth (pullback.snd f ((Spec (.of R)).fromSpecResidueField s)))
  have : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian g
  have : IsNoetherian F := {}
  have range : Set.range e = {t | f t = s} := f.range_fiberι s
  have overBase (t : F) : f (e t) = s := by
    have h : e t ∈ Set.range e := ⟨t, rfl⟩
    rwa [range] at h
  have lift {t : Y} (h : f t = s) : ∃ x : F, e x = t := by
    change t ∈ Set.range e
    rw [range]
    exact h
  let C (z : F) : irreducibleComponents F :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  let η (z : F) := genericPoints.ofComponent (C z)
  have generic (z : F) : IsGenericPoint (η z).val (irreducibleComponent z) :=
    genericPoints.isGenericPoint_ofComponent (C z)
  have openC (z : F) : IsOpen (irreducibleComponent z) :=
    (@Stacks.Chow.isClopen_irreducibleComponent_of_smooth _ _ F g hg z).isOpen
  have maximal (z : F) (t : Y) (h : t ⤳ e (η z).val) (ht : f t = s) :
      t = e (η z).val := by
    obtain ⟨x, rfl⟩ := lift ht
    exact congrArg e (TopologicalSpace.forall_specializes_eq_of_mem_genericPoints
      (η z).property x (e.isEmbedding.isInducing.specializes_iff.mp h))
  have identify (z : F) (t : Y)
      (hm : ∀ w : Y, w ⤳ t → f w = s → w = t) (ht : f t = s) (h : t ⤳ e z) :
      t = e (η z).val := by
    obtain ⟨x, rfl⟩ := lift ht
    have hx : x ∈ irreducibleComponent z :=
      (e.isEmbedding.isInducing.specializes_iff.mp h).mem_open (openC z)
        mem_irreducibleComponent
    exact (hm _ (((generic z).specializes hx).map e.continuous) (overBase _)).symm
  refine ⟨?_, ?_, ?_⟩
  · have finite : (genericPoints F).Finite :=
      genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    apply (finite.image e).subset
    rintro t ⟨ht, hm⟩
    obtain ⟨z, rfl⟩ := lift ht
    exact ⟨_, (η z).property, (identify z _ hm ht (specializes_refl _)).symm⟩
  · intro t ht
    obtain ⟨z, rfl⟩ := lift ht
    refine ⟨e (η z).val, ⟨⟨overBase _, maximal z⟩,
      ((generic z).specializes mem_irreducibleComponent).map e.continuous⟩, ?_⟩
    rintro u ⟨⟨hu, hm⟩, h⟩
    exact identify z u hm hu h
  · intro t ht hm
    obtain ⟨z, rfl⟩ := lift ht
    have hz := identify z _ hm ht (specializes_refl _)
    have closed : Topology.IsClosedEmbedding e := by
      refine ⟨e.isEmbedding, ?_⟩
      rw [range]
      exact ((PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr
        (IsLocalRing.maximalIdeal.isMaximal R)).preimage f.continuous
    let V : Y.Opens := ⟨(e '' (irreducibleComponent z)ᶜ)ᶜ,
      (closed.isClosedMap _ (openC z).isClosed_compl).isOpen_compl⟩
    have includePoint {x : F} (hx : x ∈ irreducibleComponent z) : e x ∈ V := by
      rintro ⟨w, hw, he⟩
      exact hw (e.isEmbedding.injective he ▸ hx)
    refine ⟨V, includePoint mem_irreducibleComponent, ?_, ?_, ?_⟩
    · rintro _ h ⟨w, _, rfl⟩
      exact h (overBase w)
    · intro u hu h
      obtain ⟨w, rfl⟩ := lift h
      rw [hz]
      exact ((generic z).specializes (by
        by_contra hn
        exact hu ⟨w, hn, rfl⟩)).map e.continuous
    · intro u hu h
      rw [hz] at h
      obtain ⟨w, rfl⟩ := lift hu
      apply includePoint
      rw [← (generic z).def]
      exact (e.isEmbedding.isInducing.specializes_iff.mp h).mem_closure

namespace NeronModelInfra

namespace ModelCharts

section Graph

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K]
    {A B T : Scheme.{u}} {t : T ⟶ Spec (.of K)}
    (p : A ⟶ Spec (.of R)) (q : B ⟶ Spec (.of R))
    (a : SchemeHomOver (pullback.snd p (specGenericFibreInclusion R K)) t)
    (b : SchemeHomOver (pullback.snd q (specGenericFibreInclusion R K)) t)

/-- The graph of the identification on the generic fibre. -/
noncomputable def graph : pullback a.val b.val ⟶ pullback p q :=
  pullback.map _ _ _ _ (pullback.fst p (specGenericFibreInclusion R K))
    (pullback.fst q (specGenericFibreInclusion R K)) (t ≫ specGenericFibreInclusion R K)
    (by rw [← Category.assoc, a.property, pullback.condition])
    (by rw [← Category.assoc, b.property, pullback.condition])

theorem graph_left : graph p q a b ≫ pullback.fst p q =
    pullback.fst a.val b.val ≫ pullback.fst p (specGenericFibreInclusion R K) :=
  pullback.lift_fst _ _ _

theorem graph_right : graph p q a b ≫ pullback.snd p q =
    pullback.snd a.val b.val ≫ pullback.fst q (specGenericFibreInclusion R K) :=
  pullback.lift_snd _ _ _

/-- Changing both charts gives a square of graphs. The two maps of
products are computed by the same pullback functor. -/
theorem graph_square {A' B' : Scheme.{u}} (p' : A' ⟶ Spec (.of R)) (q' : B' ⟶ Spec (.of R))
    (a' : SchemeHomOver (pullback.snd p' (specGenericFibreInclusion R K)) t)
    (b' : SchemeHomOver (pullback.snd q' (specGenericFibreInclusion R K)) t)
    (j : A' ⟶ A) (l : B' ⟶ B) (r : pullback p' (specGenericFibreInclusion R K) ⟶
      pullback p (specGenericFibreInclusion R K)) (s : pullback q' (specGenericFibreInclusion R K) ⟶
      pullback q (specGenericFibreInclusion R K))
    (u : pullback a'.val b'.val ⟶ pullback a.val b.val) (v : pullback p' q' ⟶ pullback p q)
    (hr : r ≫ pullback.fst p _ = pullback.fst p' (specGenericFibreInclusion R K) ≫ j)
    (hs : s ≫ pullback.fst q _ = pullback.fst q' (specGenericFibreInclusion R K) ≫ l)
    (hu : u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ r)
    (hu' : u ≫ pullback.snd _ _ = pullback.snd _ _ ≫ s)
    (hv : v ≫ pullback.fst p q = pullback.fst p' q' ≫ j)
    (hv' : v ≫ pullback.snd p q = pullback.snd p' q' ≫ l) :
    u ≫ graph p q a b = graph p' q' a' b' ≫ v := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, graph_left, hv, ← Category.assoc, hu,
      Category.assoc, hr, ← Category.assoc (graph _ _ _ _), graph_left, Category.assoc]
  · rw [Category.assoc, Category.assoc, graph_right, hv', ← Category.assoc, hu',
      Category.assoc, hs, ← Category.assoc (graph _ _ _ _), graph_right, Category.assoc]

/-- Restricting just the first chart preserves the cartesian square of
the graph with its ambient product. -/
theorem graph_restrict (U : A.Opens) :
    let j : SchemeHomOver (U.ι ≫ p) p := ⟨U.ι, rfl⟩
    let a' := schemeHomOverComp (genericFibreRestrict R K _ _ j) a
    ∃ u v, IsPullback u (graph (U.ι ≫ p) q a' b) (graph p q a b) v ∧
      IsPullback v (pullback.fst (U.ι ≫ p) q) (pullback.fst p q) U.ι := by
  intro j a'
  let r := (genericFibreRestrict R K _ _ j).val
  have first : IsPullback r (pullback.fst (U.ι ≫ p) (specGenericFibreInclusion R K))
      (pullback.fst p (specGenericFibreInclusion R K)) U.ι :=
    fibreRestrictAlong_cartesian _ _ _ j
  let v := (fibreRestrictAlong q p (U.ι ≫ p) j).val
  have lower : IsPullback v (pullback.fst (U.ι ≫ p) q) (pullback.fst p q) U.ι :=
    fibreRestrictAlong_cartesian q _ _ j
  let k : SchemeHomOver a'.val a.val := ⟨r, rfl⟩
  let u := (fibreRestrictAlong b.val a.val a'.val k).val
  have upper : IsPullback u (pullback.fst a'.val b.val) (pullback.fst a.val b.val) r :=
    fibreRestrictAlong_cartesian _ _ _ k
  refine ⟨u, v, IsPullback.of_bot ?_ ?_ lower, lower⟩
  · rw [graph_left, graph_left]
    exact upper.paste_vert first
  · refine graph_square p q a b _ _ a' b U.ι (𝟙 _) r (𝟙 _) u v first.w
      ((Category.id_comp _).trans (Category.comp_id _).symm) upper.w ?_ lower.w ?_
    · exact (fibreRestrictAlong_coe_comp_snd _ _ _ k).trans (Category.comp_id _).symm
    · exact (fibreRestrictAlong_coe_comp_snd _ _ _ j).trans (Category.comp_id _).symm

/-- Extend a map from an open of an open by viewing its domain in the
ambient scheme. The generic-fibre equation is functorial in that domain. -/
theorem extension_on_image (U : A.Opens) (V : U.toScheme.Opens)
    (u : SchemeHomOver (V.ι ≫ U.ι ≫ p) q)
    (eq : (genericFibreRestrict R K _ _ u).val ≫ b.val =
      (genericFibreRestrict R K (U.ι ≫ p) (V.ι ≫ U.ι ≫ p) ⟨V.ι, rfl⟩).val ≫
        (schemeHomOverComp (genericFibreRestrict R K p (U.ι ≫ p) ⟨U.ι, rfl⟩) a).val) :
    ∃ v : SchemeHomOver ((U.ι ''ᵁ V).ι ≫ p) q,
      (genericFibreRestrict R K _ _ v).val ≫ b.val =
        (genericFibreRestrict R K p ((U.ι ''ᵁ V).ι ≫ p) ⟨(U.ι ''ᵁ V).ι, rfl⟩).val ≫ a.val := by
  let i : SchemeHomOver (U.ι ≫ p) p := ⟨U.ι, rfl⟩
  let j : SchemeHomOver (V.ι ≫ U.ι ≫ p) (U.ι ≫ p) := ⟨V.ι, rfl⟩
  let l : SchemeHomOver ((U.ι ''ᵁ V).ι ≫ p) (V.ι ≫ U.ι ≫ p) :=
    ⟨(U.ι.isoImage V).inv, by rw [← Category.assoc V.ι, ← Category.assoc,
      Scheme.Hom.isoImage_inv_ι]⟩
  have ambient : (⟨(U.ι ''ᵁ V).ι, rfl⟩ : SchemeHomOver ((U.ι ''ᵁ V).ι ≫ p) p) =
      schemeHomOverComp l (schemeHomOverComp j i) :=
    Subtype.ext (Scheme.Hom.isoImage_inv_ι U.ι V).symm
  refine ⟨schemeHomOverComp l u, ?_⟩
  rw [ambient]
  simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_coe, Category.assoc]
  exact congrArg ((genericFibreRestrict R K _ _ l).val ≫ ·) eq

end Graph

/-- In a noetherian product the image of the closed boundary attains
the generic point of the special fibre whenever its closure contains it. -/
private theorem hit {X A : Scheme.{u}} [IsNoetherian X] [IsNoetherian A]
    (p : X ⟶ A) [LocallyOfFinitePresentation p] [QuasiCompact p] {D : Set X} (closed : IsClosed D)
    {x : A} (mem : x ∈ closure (p '' D)) (gen : ∀ y ∈ D, x ⤳ p y) :
    ∃ y ∈ D, p y = x :=
  mem_image_of_mem_closure_image_of_forall_specializes p
    (isConstructible_compl.mp ((TopologicalSpace.NoetherianSpace.isCompact Dᶜ).isConstructible
      closed.isOpen_compl)) mem gen

end ModelCharts

open ModelCharts in
theorem not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (CommRingCat.of R)) (f₂ : Y₂ ⟶ Spec (CommRingCat.of R))
    (hf₁ : Smooth f₁ ∧ IsSeparated f₁ ∧ LocallyOfFiniteType f₁ ∧ QuasiCompact f₁)
    (hf₂ : Smooth f₂ ∧ IsSeparated f₂ ∧ LocallyOfFiniteType f₂ ∧ QuasiCompact f₂)
    (e₁ : SchemeHomOver (pullback.snd f₁ (specGenericFibreInclusion R K)) gK) (he₁ : IsIso e₁.val)
    (e₂ : SchemeHomOver (pullback.snd f₂ (specGenericFibreInclusion R K)) gK) (he₂ : IsIso e₂.val)
    (ξ₁ : ↥Y₁) (hξ₁ : f₁.base ξ₁ = IsLocalRing.closedPoint R)
    (hξ₁gen : ∀ y : ↥Y₁, f₁.base y = IsLocalRing.closedPoint R → ξ₁ ⤳ y)
    (hne : ∀ (U : Y₁.Opens), ξ₁ ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f₁) f₂,
      (genericFibreRestrict R K f₂ (U.ι ≫ f₁) u).val ≫ e₂.val ≠
        (genericFibreRestrict R K f₁ (U.ι ≫ f₁) ⟨U.ι, rfl⟩).val ≫ e₁.val)
    (δ : pullback e₁.val e₂.val ⟶ pullback f₁ f₂)
    (hδ₁ : δ ≫ pullback.fst f₁ f₂ = pullback.fst e₁.val e₂.val ≫ pullback.fst f₁
      (specGenericFibreInclusion R K))
    (hδ₂ : δ ≫ pullback.snd f₁ f₂ = pullback.snd e₁.val e₂.val ≫ pullback.fst f₂
      (specGenericFibreInclusion R K)) :
    ξ₁ ∉ closure ((pullback.fst f₁ f₂).base ''
      (closure (Set.range δ.base) ∩
        {q | f₁.base ((pullback.fst f₁ f₂).base q) = IsLocalRing.closedPoint R})) := by
  intro mem
  have : Smooth f₁ := hf₁.1
  have : Smooth f₂ := hf₂.1
  have : LocallyOfFiniteType f₂ := hf₂.2.2.1
  have : QuasiCompact f₁ := hf₁.2.2.2
  have : QuasiCompact f₂ := hf₂.2.2.2
  have : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian f₁
  have : CompactSpace Y₁ := QuasiCompact.compactSpace_of_compactSpace f₁
  have : IsNoetherian Y₁ := {}
  have : IsLocallyNoetherian (pullback f₁ f₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f₁ f₂)
  have : CompactSpace ↥(pullback f₁ f₂ : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f₁ f₂)
  have : IsNoetherian (pullback f₁ f₂) := {}
  have eq : δ = graph f₁ f₂ e₁ e₂ :=
    pullback.hom_ext (hδ₁.trans (graph_left _ _ _ _).symm)
      (hδ₂.trans (graph_right _ _ _ _).symm)
  subst δ
  obtain ⟨y, ⟨hy, _⟩, atPoint⟩ := hit (pullback.fst f₁ f₂)
    (isClosed_closure.inter ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage
      (f₁.continuous.comp (pullback.fst f₁ f₂).continuous))) mem (fun z h => hξ₁gen _ h.2)
  have domains (y : Y₁) : IsDomain (Y₁.presheaf.stalk y) :=
    (Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R f₁ y).1
  let U : Y₁.Opens := ⟨irreducibleComponent ξ₁,
    Scheme.isOpen_irreducibleComponent_of_isDomain_stalk Y₁ domains _
      (irreducibleComponent_mem_irreducibleComponents ξ₁)⟩
  have reduced (y : Y₁) : _root_.IsReduced (Y₁.presheaf.stalk y) := inferInstance
  have : AlgebraicGeometry.IsReduced Y₁ := isReduced_of_isReduced_stalk Y₁
  have : IrreducibleSpace U.toScheme :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let x : U.toScheme := ⟨ξ₁, mem_irreducibleComponent⟩
  let p := U.ι ≫ f₁
  let j : SchemeHomOver p f₁ := ⟨U.ι, rfl⟩
  let a := schemeHomOverComp (genericFibreRestrict R K _ _ j) e₁
  let d := graph p f₂ a e₂
  obtain ⟨u, v, square, lower⟩ := graph_restrict f₁ f₂ e₁ e₂ U
  have : IsOpenImmersion v := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    lower.flip inferInstance
  obtain ⟨z, rfl⟩ : y ∈ Set.range v := by
    rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback lower]
    exact ⟨x, atPoint.symm⟩
  have zmem : z ∈ closure (Set.range d) := by
    rw [show Set.range d = v ⁻¹' Set.range (graph f₁ f₂ e₁ e₂) from
      Stacks.Hilbert.DoubledLine.range_fst_of_isPullback square.flip,
      ← v.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage v.continuous]
    exact hy
  have zx : pullback.fst p f₂ z = x := by
    apply U.ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← lower.w]
    exact atPoint
  have : IsIso e₁.val := he₁
  have : IsOpenImmersion (genericFibreRestrict R K _ _ j).val :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (fibreRestrictAlong_cartesian (specGenericFibreInclusion R K) _ _ j).flip
      (inferInstanceAs (IsOpenImmersion U.ι))
  have ha : IsOpenImmersion a.val := by
    change IsOpenImmersion ((genericFibreRestrict R K _ _ j).val ≫ e₁.val)
    infer_instance
  have hp := finite_open f₁ hf₁ U
  have gen (y : U.toScheme) (h : p y = IsLocalRing.closedPoint R) : x ⤳ y :=
    U.ι.isOpenEmbedding.isEmbedding.toIsInducing.specializes_iff.mp (hξ₁gen (U.ι y) h)
  obtain ⟨o, locus, supp⟩ :=
    isOpenImmersion_toImage_and_range_toImage_and_range_imageInc_of_genericFibre K gK
      p f₂ hp hf₂ a ha e₂ he₂ d (graph_left _ _ _ _) (graph_right _ _ _ _)
  obtain ⟨w, rfl⟩ : z ∈ Set.range d.imageι := supp.ge zmem
  have iso := isIso_stalkMap_imageInc_fst_of_fst_eq K gK p f₂ hp hf₂ a ha e₂ he₂ x hξ₁ gen
    d (graph_left _ _ _ _) (graph_right _ _ _ _) w zx
  obtain ⟨V, hv, b, hb⟩ := exists_nhds_extension_of_isIso_stalkMap_imageInc_fst K gK p f₂ hp hf₂
    a ha e₂ he₂ x hξ₁ d (graph_left _ _ _ _) (graph_right _ _ _ _) o locus w zx iso
  obtain ⟨c, hc⟩ := extension_on_image f₁ f₂ e₁ e₂ U V b hb
  exact hne (U.ι ''ᵁ V) ⟨x, hv, rfl⟩ c hc

namespace ModelCharts

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private theorem covers {A : Scheme.{u}} (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (p : A ⟶ Spec (.of R)) (U : A.Opens)
    (h : ∀ y : A, p y ≠ IsLocalRing.closedPoint R → y ∈ U) :
    IsIso (genericFibreRestrict R K p (U.ι ≫ p) ⟨U.ι, rfl⟩).val := by
  let j : SchemeHomOver (U.ι ≫ p) p := ⟨U.ι, rfl⟩
  have : IsOpenImmersion j.val := inferInstanceAs (IsOpenImmersion U.ι)
  exact isIso_genericFibreRestrict_of_covers_generic K j fun y hy => ⟨⟨y, h y hy⟩, rfl⟩

variable {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]

/-- An immersion whose image closure has no point in the special fibre
has no boundary. This uses the description of the image of the generic
graph inside its scheme-theoretic image. -/
private theorem closed_graph {A B T : Scheme.{u}} (t : T ⟶ Spec (.of K))
    [IsSeparated t] [LocallyOfFiniteType t] [QuasiCompact t]
    (p : A ⟶ Spec (.of R)) (q : B ⟶ Spec (.of R))
    (hp : Smooth p ∧ IsSeparated p ∧ LocallyOfFiniteType p ∧ QuasiCompact p)
    (hq : Smooth q ∧ IsSeparated q ∧ LocallyOfFiniteType q ∧ QuasiCompact q)
    (a : SchemeHomOver (pullback.snd p (specGenericFibreInclusion R K)) t)
    (b : SchemeHomOver (pullback.snd q (specGenericFibreInclusion R K)) t)
    [IsIso a.val] [IsIso b.val]
    (empty : ∀ x ∈ closure (Set.range (graph p q a b)),
      p (pullback.fst p q x) ≠ IsLocalRing.closedPoint R) :
    IsClosedImmersion (graph p q a b) := by
  let d := graph p q a b
  obtain ⟨_, locus, supp⟩ :=
    isOpenImmersion_toImage_and_range_toImage_and_range_imageInc_of_genericFibre
      K t p q hp hq a inferInstance b inferInstance d (graph_left _ _ _ _) (graph_right _ _ _ _)
  have surj : Function.Surjective d.toImage := by
    intro x
    change x ∈ Set.range d.toImage.base
    rw [locus]
    exact empty (d.imageι x) (supp.le ⟨x, rfl⟩)
  have : IsOpenImmersion (d ≫ pullback.fst p q) := by
    unfold d
    rw [graph_left]
    infer_instance
  change IsClosedImmersion d
  apply IsClosedImmersion.iff_isPreimmersion.mpr
  have : IsImmersion d := IsImmersion.of_comp d (pullback.fst p q)
  refine ⟨inferInstance, ?_⟩
  have e : Set.range d = Set.range d.imageι := by
    have sq : d.toImage ≫ d.imageι = d := Scheme.Hom.toImage_imageι d
    exact (congrArg (fun j : _ ⟶ pullback p q => Set.range j) sq.symm).trans
      (surj.range_comp d.imageι)
  rw [e]
  exact d.imageι.isClosedEmbedding.isClosed_range

/-- Restrict all the charts at once, avoiding finitely many closed
subsets in each closed fibre. -/
private theorem avoid {I : Type u} [Finite I] {Y : I → Scheme.{u}}
    (p : ∀ i, Y i ⟶ Spec (.of R)) (x : ∀ i, Y i)
    (bad : ∀ i, I → Set (Y i)) (cl : ∀ i j, IsClosed (bad i j))
    (sp : ∀ i j, ∀ y ∈ bad i j, p i y = IsLocalRing.closedPoint R)
    (good : ∀ i j, i ≠ j → x i ∉ bad i j) :
    ∃ V : ∀ i, (Y i).Opens, (∀ i, x i ∈ V i) ∧
      (∀ i y, p i y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      ∀ i j, i ≠ j → ∀ y ∈ V i, y ∉ bad i j := by
  let V (i : I) : (Y i).Opens := ⟨⋂ j : {j // i ≠ j}, (bad i j.val)ᶜ,
    isOpen_iInter_of_finite fun j => (cl i j.val).isOpen_compl⟩
  exact ⟨V, fun i => Set.mem_iInter.mpr fun j => good i j.val j.property,
    fun i y hy => Set.mem_iInter.mpr fun j h => hy (sp i j.val y h),
    fun i j ne y hy => Set.mem_iInter.mp hy ⟨j, ne⟩⟩

end ModelCharts

open ModelCharts in
theorem exists_opens_forall_isClosedImmersion_of_forall_ne_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
      IsIso (e i).val)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).val ≫ (e j).val ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).val ≫ (e i).val) :
    ∃ V : ∀ i, (Y i).Opens,
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsIso (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).val) ∧
      ∀ i j, i ≠ j →
        ∀ δ : pullback
              (schemeHomOverComp (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩)
                (e i)).val
              (schemeHomOverComp (genericFibreRestrict R K (f j) ((V j).ι ≫ f j) ⟨(V j).ι, rfl⟩)
                (e j)).val ⟶
            pullback ((V i).ι ≫ f i) ((V j).ι ≫ f j),
          δ ≫ pullback.fst ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.fst _ _ ≫ pullback.fst ((V i).ι ≫ f i) (specGenericFibreInclusion R K) →
          δ ≫ pullback.snd ((V i).ι ≫ f i) ((V j).ι ≫ f j) =
            pullback.snd _ _ ≫ pullback.fst ((V j).ι ≫ f j) (specGenericFibreInclusion R K) →
          IsClosedImmersion δ := by
  let bad (i j : ι) := closure ((pullback.fst (f i) (f j)) ''
    (closure (Set.range (graph (f i) (f j) (e i) (e j))) ∩
      {q | f i (pullback.fst (f i) (f j) q) = IsLocalRing.closedPoint R}))
  have special (i j : ι) : bad i j ⊆ {y | f i y = IsLocalRing.closedPoint R} :=
    closure_minimal (by rintro _ ⟨q, h, rfl⟩; exact h.2)
      ((IsLocalRing.isClosed_singleton_closedPoint (R := R)).preimage (f i).continuous)
  have good (i j : ι) (ne : i ≠ j) : ξ i ∉ bad i j :=
    not_mem_closure_image_fst_closure_range_of_forall_not_exists_extension
      K gK (f i) (f j) (hf i) (hf j) (e i) (he i) (e j) (he j) (ξ i)
      (hξ i) (hξgen i) (hne i j ne) _ (graph_left _ _ _ _) (graph_right _ _ _ _)
  obtain ⟨V, atV, gen, disjoint⟩ := avoid f ξ bad (fun _ _ => isClosed_closure)
    (fun i j _ h => special i j h) good
  let p (i : ι) := (V i).ι ≫ f i
  let r (i : ι) := genericFibreRestrict R K (f i) (p i) ⟨(V i).ι, rfl⟩
  let a (i : ι) := schemeHomOverComp (r i) (e i)
  have rIso (i : ι) : IsIso (r i).val := covers K (f i) (V i) (gen i)
  have aIso (i : ι) : IsIso (a i).val := by
    have : IsIso (e i).val := he i
    change IsIso ((r i).val ≫ (e i).val)
    infer_instance
  refine ⟨V, atV, gen, rIso, ?_⟩
  intro i j ne δ l h
  have eq : δ = graph (p i) (p j) (a i) (a j) :=
    pullback.hom_ext (l.trans (graph_left _ _ _ _).symm) (h.trans (graph_right _ _ _ _).symm)
  rw [eq]
  apply closed_graph gK (p i) (p j) (finite_open _ (hf i) (V i))
    (finite_open _ (hf j) (V j)) (a i) (a j)
  let u := pullback.map (a i).val (a j).val (e i).val (e j).val
    (r i).val (r j).val (𝟙 XK) (Category.comp_id _) (Category.comp_id _)
  let v := pullback.map (p i) (p j) (f i) (f j) (V i).ι (V j).ι (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)
  have left : v ≫ pullback.fst (f i) (f j) = pullback.fst (p i) (p j) ≫ (V i).ι :=
    pullback.lift_fst _ _ _
  have sq := graph_square (f i) (f j) (e i) (e j) (p i) (p j) (a i) (a j)
    (V i).ι (V j).ι (r i).val (r j).val u v
    (genericFibreRestrict_coe_comp_fst _ _ _ _ _) (genericFibreRestrict_coe_comp_fst _ _ _ _ _)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) left (pullback.lift_snd _ _ _)
  intro z hz hs
  have inClosure : v z ∈ closure (Set.range (graph (f i) (f j) (e i) (e j))) := by
    have inside : Set.range (graph (p i) (p j) (a i) (a j)) ⊆
        v ⁻¹' closure (Set.range (graph (f i) (f j) (e i) (e j))) := by
      rintro _ ⟨x, rfl⟩
      apply subset_closure
      exact ⟨u x, congrArg (fun d : pullback (a i).val (a j).val ⟶
        pullback (f i) (f j) => d x) sq⟩
    exact closure_minimal inside (isClosed_closure.preimage v.continuous) hz
  have first : pullback.fst (f i) (f j) (v z) = (V i).ι (pullback.fst (p i) (p j) z) :=
    congrArg (fun m : pullback (p i) (p j) ⟶ Y i => m z) left
  apply disjoint i j ne _ (pullback.fst (p i) (p j) z).property
  apply subset_closure
  exact ⟨v z, ⟨inClosure, (congrArg (f i).base first).trans hs⟩, first⟩

open ModelCharts in
theorem exists_model_openCover_of_forall_ne_not_exists_extension
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} (gK : XK ⟶ Spec (CommRingCat.of K))
    [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    {ι : Type u} [Finite ι] [Nonempty ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Spec (CommRingCat.of R))
    (hf : ∀ i, Smooth (f i) ∧ IsSeparated (f i) ∧ LocallyOfFiniteType (f i) ∧ QuasiCompact (f i))
    (e : ∀ i, SchemeHomOver (pullback.snd (f i) (specGenericFibreInclusion R K)) gK) (he : ∀ i,
      IsIso (e i).val)
    (ξ : ∀ i, ↥(Y i)) (hξ : ∀ i, (f i).base (ξ i) = IsLocalRing.closedPoint R)
    (hξgen : ∀ i (y : ↥(Y i)), (f i).base y = IsLocalRing.closedPoint R → ξ i ⤳ y)
    (hne : ∀ i j, i ≠ j → ∀ (U : (Y i).Opens), ξ i ∈ U → ∀ u : SchemeHomOver (U.ι ≫ f i) (f j),
      (genericFibreRestrict R K (f j) (U.ι ≫ f i) u).val ≫ (e j).val ≠
        (genericFibreRestrict R K (f i) (U.ι ≫ f i) ⟨U.ι, rfl⟩).val ≫ (e i).val) :
    ∃ (X : Scheme.{u}) (g : X ⟶ Spec (CommRingCat.of R))
      (eX : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK)
      (V : ∀ i, (Y i).Opens) (j : ∀ i, SchemeHomOver ((V i).ι ≫ f i) g),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧ IsIso eX.val ∧
      (∀ i, ξ i ∈ V i) ∧
      (∀ i (y : ↥(Y i)), (f i).base y ≠ IsLocalRing.closedPoint R → y ∈ V i) ∧
      (∀ i, IsOpenImmersion (j i).val) ∧
      (∀ i, (genericFibreRestrict R K g ((V i).ι ≫ f i) (j i)).val ≫ eX.val =
        (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩).val ≫ (e i).val) ∧
      (∀ x : ↥X, ∃ i, x ∈ Set.range (j i).val.base) := by
  obtain ⟨V, atV, gen, iso, separated⟩ :=
    exists_opens_forall_isClosedImmersion_of_forall_ne_not_exists_extension
      K gK Y f hf e he ξ hξ hξgen hne
  let restricted (i : ι) := schemeHomOverComp
    (genericFibreRestrict R K (f i) ((V i).ι ≫ f i) ⟨(V i).ι, rfl⟩) (e i)
  have coord (i : ι) : IsIso (restricted i).val := by
    have : IsIso (e i).val := he i
    unfold restricted
    rw [schemeHomOverComp_coe]
    infer_instance
  obtain ⟨X, p, a, b, sm, sep, ft, qc, isom, rest⟩ :=
    exists_model_openCover_of_forall_isClosedImmersion_pullback_lift K gK
      (fun i => (V i).toScheme) (fun i => (V i).ι ≫ f i)
      (fun i => finite_open _ (hf i) (V i)) restricted coord separated
  exact ⟨X, p, a, V, b, sm, sep, ft, qc, isom, atV, gen, rest⟩

end NeronModelInfra
