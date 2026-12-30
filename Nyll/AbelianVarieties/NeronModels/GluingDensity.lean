/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Nyll.AbelianVarieties.NeronModels.Density
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.NoetherianSpace
import StacksFrontier.Topology.Sober.Generization
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange

/-! # Density on translated multiplication charts -/

@[expose] public section

namespace AbelianVarieties.NOSProofs.GluingFibreDensity

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    TopologicalSpace Topology

universe u

namespace TranslationCharts

open AbelianVarieties.NOSProofs.DensityBaseChange.FibreDensity
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication

section Topology

/-- In a Noetherian fibre, the component of a maximal point contains a
nonempty open. Its intersection with the given dense open detects the point. -/
private theorem maximal_mem {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]
    [NoetherianSpace X] {W : Set X} (op : IsOpen W) (h : Dense W) (x : X)
    (hx : ∀ y, y ⤳ x → y = x) : x ∈ W := by
  have component := TopologicalSpace.mem_genericPoints_of_forall_specializes_eq hx
  obtain ⟨V, ho, hn, hv⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent
    (closure ({x} : Set X)) component
  obtain ⟨z, hz, hz'⟩ := h.inter_open_nonempty V ho hn
  exact (show x ⤳ z from specializes_iff_mem_closure.mpr (hv hz)).mem_open op hz'

theorem dense_of_forall_maximal_mem {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X]
    {W : Set X} (hW : ∀ x : X, (∀ x' : X, x' ⤳ x → x' = x) → x ∈ W) :
    Dense W := by
  intro x
  let C : irreducibleComponents X :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  let η := genericPoints.ofComponent C
  have mem := hW η.val (TopologicalSpace.forall_specializes_eq_of_mem_genericPoints η.property)
  exact closure_mono (Set.singleton_subset_iff.mpr mem)
    ((genericPoints.isGenericPoint_ofComponent C).specializes mem_irreducibleComponent).mem_closure

theorem dense_fibre_image_of_homeomorph {X Z : Type*} [TopologicalSpace X] (e : X ≃ₜ X) (p p' : X →
    Z)
    (he : ∀ q, p (e q) = p' q) {S : Set X} (x : Z)
    (h : Dense ((Subtype.val : {q : X // p' q = x} → X) ⁻¹' S)) :
    Dense ((Subtype.val : {q : X // p q = x} → X) ⁻¹' (e '' S)) := by
  rw [← denseIn_setOf_iff, DenseIn.image_iff e.isEmbedding.isInducing
    (show DenseIn (Set.range e) {q | p q = x} from by
      rw [e.surjective.range_eq, DenseIn, Set.univ_inter]
      exact subset_closure)]
  have fibre : e ⁻¹' {q | p q = x} = {q | p' q = x} := by
    ext q
    change p (e q) = x ↔ p' q = x
    rw [he]
  rw [fibre, denseIn_setOf_iff]
  exact h

end Topology

section Engine

variable {S Y : Scheme.{u}} (y : Y ⟶ S)

/-- A subset meeting every maximal point in each fibre is dense in every
fibre. Base change then applies without any flatness hypothesis on the base. -/
private theorem dense_of_relative_maxima (W : Set Y)
    (hW : ∀ p : Y, (∀ q : Y, q ⤳ p → y q = y p → q = p) → p ∈ W) (s : S) :
    Dense ((Subtype.val : {p : Y // y p = s} → Y) ⁻¹' W) := by
  rw [dense_fibre_iff]
  apply dense_of_forall_maximal_mem
  intro t ht
  let e := y.fiberι s
  have lies (w : y.fiber s) : y (e w) = s := by
    have h : e w ∈ Set.range (y.fiberι s) := ⟨w, rfl⟩
    rwa [y.range_fiberι] at h
  apply hW (e t)
  intro q hq eq
  obtain ⟨w, rfl⟩ : q ∈ Set.range (y.fiberι s) := by
    rw [y.range_fiberι]
    exact eq.trans (lies t)
  exact congrArg e (ht w (e.isEmbedding.isInducing.specializes_iff.mp hq))

end Engine

/-- A square over a product is cartesian if its composite with the
other projection is. This applies to both section graphs and translations. -/
private theorem cartesianCoordinate {T P X Y S : Scheme.{u}}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (prod : IsPullback p q f g) {i : T ⟶ P} {D : Scheme.{u}} {r : T ⟶ D} {j : D ⟶ Y}
    (comm : i ≫ q = r ≫ j) (outer : IsPullback (i ≫ p) r f (j ≫ g)) :
    IsPullback i r q j :=
  IsPullback.of_right outer comm prod

section Setup

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)

@[reassoc]
theorem fst_y : pullback.fst y y ≫ y = pullback.snd y y ≫ y := pullback.condition

@[reassoc]
theorem m_y : m.val ≫ y = U.ι ≫ pullback.fst y y ≫ y := m.property

theorem m_eq_Phi_snd : m.val = firstMultiplicationChart y U m ≫ pullback.snd y y :=
    (pullback.lift_snd _ _ _).symm

theorem universallyOpen_m [Smooth y] [IsOpenImmersion (firstMultiplicationChart y U m)]
    : UniversallyOpen m.val := by
  exact (m_eq_Phi_snd y U m).symm ▸
    (inferInstance : UniversallyOpen (firstMultiplicationChart y U m ≫ pullback.snd y y))

variable (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

/-- Constant relative point defined by the chosen section. -/
def constantPoint : SchemeHomOver y y :=
  ⟨y ≫ a, by rw [Category.assoc, ha, Category.comp_id]⟩

/-- The graph with constant first coordinate. -/
def jA : Y ⟶ pullback y y :=
  pairOverBase (constantPoint y a ha) (schemeHomOverId y)

/-- The graph with constant second coordinate. -/
def kA : Y ⟶ pullback y y :=
  pairOverBase (schemeHomOverId y) (constantPoint y a ha)

@[reassoc (attr := simp)]
theorem jA_fst : jA y a ha ≫ pullback.fst y y = y ≫ a := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem jA_snd : jA y a ha ≫ pullback.snd y y = 𝟙 Y := pullback.lift_snd _ _ _
@[reassoc (attr := simp)]
theorem kA_fst : kA y a ha ≫ pullback.fst y y = 𝟙 Y := pullback.lift_fst _ _ _
@[reassoc (attr := simp)]
theorem kA_snd : kA y a ha ≫ pullback.snd y y = y ≫ a := pullback.lift_snd _ _ _

include ha in
private theorem sectionSquare {P : Scheme.{u}} {p q : P ⟶ Y} (prod : IsPullback p q y y)
    {i : Y ⟶ P} (h₁ : i ≫ p = 𝟙 _) (h₂ : i ≫ q = y ≫ a) : IsPullback i y q a := by
  apply cartesianCoordinate prod h₂
  rw [h₁, ha]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp y).trans (Category.comp_id y).symm⟩

theorem isPullback_jA : IsPullback (jA y a ha) y (pullback.fst y y) a :=
  sectionSquare y a ha (IsPullback.of_hasPullback y y).flip (jA_snd y a ha) (jA_fst y a ha)

theorem isPullback_kA : IsPullback (kA y a ha) y (pullback.snd y y) a :=
  sectionSquare y a ha (IsPullback.of_hasPullback y y) (kA_fst y a ha) (kA_snd y a ha)

include ha in
private theorem closedSection [IsSeparated y] : IsClosedImmersion a := by
  have : IsClosedImmersion (a ≫ y) := by rw [ha]; infer_instance
  exact IsClosedImmersion.of_comp a y

scoped instance isClosedImmersion_jA [IsSeparated y] : IsClosedImmersion (jA y a ha) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_jA y a ha).flip
    (closedSection y a ha)

scoped instance isClosedImmersion_kA [IsSeparated y] : IsClosedImmersion (kA y a ha) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (isPullback_kA y a ha).flip
    (closedSection y a ha)

/-- The open locus where the first-coordinate section lies in the multiplication chart. -/
def Ub : Y.Opens := jA y a ha ⁻¹ᵁ U

/-- The open locus where the second-coordinate section lies in the multiplication chart. -/
def Ua : Y.Opens := kA y a ha ⁻¹ᵁ U

/-- The second-coordinate section restricted to the multiplication chart. -/
def la : (Ua y U a ha : Scheme.{u}) ⟶ U := kA y a ha ∣_ U

@[reassoc]
theorem la_ι : la y U a ha ≫ U.ι = (Ua y U a ha).ι ≫ kA y a ha := morphismRestrict_ι _ _

/-- The partial translation induced by the base section. -/
def rho : (Ua y U a ha : Scheme.{u}) ⟶ Y := la y U a ha ≫ m.val

@[reassoc]
theorem rho_y : rho y U m a ha ≫ y = (Ua y U a ha).ι ≫ y := by
  rw [rho, Category.assoc, m.property, la_ι_assoc, kA_fst_assoc]

@[reassoc]
theorem rho_kA : rho y U m a ha ≫ kA y a ha = la y U a ha ≫ secondMultiplicationChart y U m := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, kA_fst, Category.comp_id, pullback.lift_fst, rho]
  · simp only [Category.assoc, kA_snd, pullback.lift_snd, la_ι_assoc, rho_y_assoc]

theorem isPullback_rho : IsPullback (rho y U m a ha) (la y U a ha) (kA y a ha)
    (secondMultiplicationChart y U m) := by
  refine cartesianCoordinate (isPullback_kA y a ha).flip (rho_kA y U m a ha) ?_
  rw [rho_y, pullback.lift_snd]
  exact (isPullback_morphismRestrict (kA y a ha) U).flip.paste_horiz
    (isPullback_kA y a ha).flip

theorem isOpenImmersion_rho [IsOpenImmersion (secondMultiplicationChart y U m)]
    : IsOpenImmersion (rho y U m a ha) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_rho y U m a ha).flip
    inferInstance

/-- The pullback of the partial-translation domain along the first projection. -/
def Ya : (pullback y y).Opens := pullback.fst y y ⁻¹ᵁ Ua y U a ha

/-- The first projection restricted to the partial-translation domain. -/
def bY : (Ya y U a ha : Scheme.{u}) ⟶ Ua y U a ha := pullback.fst y y ∣_ Ua y U a ha

@[reassoc]
theorem bY_ι : bY y U a ha ≫ (Ua y U a ha).ι = (Ya y U a ha).ι ≫ pullback.fst y y :=
  morphismRestrict_ι _ _

/-- Apply the partial translation to the first coordinate of the product. -/
def Θ : (Ya y U a ha : Scheme.{u}) ⟶ pullback y y :=
  pairOverBase (t := (Ya y U a ha).ι ≫ pullback.fst y y ≫ y)
    ⟨bY y U a ha ≫ rho y U m a ha, by rw [Category.assoc, rho_y, bY_ι_assoc]⟩
    ⟨(Ya y U a ha).ι ≫ pullback.snd y y, by rw [Category.assoc, pullback.condition]⟩

@[reassoc (attr := simp)]
theorem Θ_fst : Θ y U m a ha ≫ pullback.fst y y = bY y U a ha ≫ rho y U m a ha := pullback.lift_fst
    _ _ _

@[reassoc (attr := simp)]
theorem Θ_snd : Θ y U m a ha ≫ pullback.snd y y = (Ya y U a ha).ι ≫ pullback.snd y y :=
  pullback.lift_snd _ _ _

theorem Θ_fst_y : Θ y U m a ha ≫ pullback.fst y y ≫ y = (Ya y U a ha).ι ≫ pullback.fst y y ≫ y := by
  rw [Θ_fst_assoc, rho_y, bY_ι_assoc]

theorem isPullback_Θ : IsPullback (Θ y U m a ha) (bY y U a ha) (pullback.fst y y) (rho y U m a ha)
    := by
  refine cartesianCoordinate (IsPullback.of_hasPullback y y).flip (Θ_fst y U m a ha) ?_
  rw [Θ_snd, rho_y]
  exact (isPullback_morphismRestrict (pullback.fst y y) (Ua y U a ha)).flip.paste_horiz
    (IsPullback.of_hasPullback y y).flip

theorem isOpenImmersion_Θ [IsOpenImmersion (secondMultiplicationChart y U m)]
    : IsOpenImmersion (Θ y U m a ha) :=
  have : IsOpenImmersion (rho y U m a ha) := isOpenImmersion_rho y U m a ha
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_Θ y U m a ha).flip
    inferInstance

/-- The locus where the translated pair is in the multiplication chart. -/
def V2 : (Ya y U a ha : Scheme.{u}).Opens := Θ y U m a ha ⁻¹ᵁ U

/-- The translated multiplication domain viewed as an open of the original product. -/
def U2 : (pullback y y).Opens := (Ya y U a ha).ι ''ᵁ V2 y U m a ha

/-- The translated-pair map restricted to the multiplication chart. -/
def θ : (V2 y U m a ha : Scheme.{u}) ⟶ U := Θ y U m a ha ∣_ U

@[reassoc]
theorem θ_ι : θ y U m a ha ≫ U.ι = (V2 y U m a ha).ι ≫ Θ y U m a ha := morphismRestrict_ι _ _

/-- Identify the restricted translation domain with its open image. -/
def eV : (V2 y U m a ha : Scheme.{u}) ≅ (U2 y U m a ha : Scheme.{u}) := (Ya y U a ha).ι.isoImage _

@[reassoc]
theorem eV_hom_ι : (eV y U m a ha).hom ≫ (U2 y U m a ha).ι = (V2 y U m a ha).ι ≫ (Ya y U a ha).ι :=
  Scheme.Hom.isoImage_hom_ι _ _

@[reassoc]
theorem eV_inv_ι : (eV y U m a ha).inv ≫ (V2 y U m a ha).ι ≫ (Ya y U a ha).ι = (U2 y U m a ha).ι :=
  Scheme.Hom.isoImage_inv_ι _ _

end Setup

section Charts

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R)) (i₁ i₂ : SchemeHomOver y y')

/-- Map product coordinates through the two open charts. -/
def ch : pullback y y ⟶ pullback y' y' :=
  pairOverBase (t := pullback.fst y y ≫ y)
    ⟨pullback.fst y y ≫ i₁.val, by rw [Category.assoc, i₁.property]⟩
    ⟨pullback.snd y y ≫ i₂.val, by rw [Category.assoc, i₂.property, pullback.condition]⟩

@[reassoc (attr := simp)]
theorem ch_fst : ch y y' i₁ i₂ ≫ pullback.fst y' y' = pullback.fst y y ≫ i₁.val :=
  pullback.lift_fst _
    _ _

@[reassoc (attr := simp)]
theorem ch_snd : ch y y' i₁ i₂ ≫ pullback.snd y' y' = pullback.snd y y ≫ i₂.val :=
  pullback.lift_snd _
    _ _

scoped instance isOpenImmersion_ch [IsOpenImmersion i₁.val] [IsOpenImmersion i₂.val] :
    IsOpenImmersion (ch y y' i₁ i₂) := by
  change IsOpenImmersion (pullback.map y y y' y' i₁.val i₂.val (𝟙 _)
    (by rw [Category.comp_id, i₁.property]) (by rw [Category.comp_id, i₂.property]))
  infer_instance

theorem range_ch [IsOpenImmersion i₁.val] [IsOpenImmersion i₂.val] :
    Set.range (ch y y' i₁ i₂) =
      (pullback.fst y' y') ⁻¹' Set.range i₁.val ∩ (pullback.snd y' y') ⁻¹' Set.range i₂.val := by
  exact Scheme.Pullback.range_map y y y' y' i₁.val i₂.val (𝟙 _)
    (by rw [Category.comp_id, i₁.property]) (by rw [Category.comp_id, i₂.property])

theorem ch_fst_y' : ch y y' i₁ i₂ ≫ pullback.fst y' y' ≫ y' = pullback.fst y y ≫ y := by
  rw [ch_fst_assoc, i₁.property]

end Charts

section Sections

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

/-- An open dense on the fibre contains every maximal point of that fibre. -/
theorem mem_of_dense_fibre [NoetherianSpace Y] (W : Set Y) (hW : IsOpen W)
    (s : Spec (.of R)) (hd : Dense ((Subtype.val : {b : Y // y b = s} → Y) ⁻¹' W))
    (x : Y) (hxs : y x = s) (hmax : ∀ q : Y, q ⤳ x → y q = y x → q = x) : x ∈ W := by
  let e := y.fiberι s
  have : NoetherianSpace (y.fiber s) := e.isEmbedding.isInducing.noetherianSpace
  obtain ⟨w, rfl⟩ : x ∈ Set.range (y.fiberι s) := by rw [y.range_fiberι]; exact hxs
  refine maximal_mem (hW.preimage e.continuous)
    ((dense_fibre_iff y s W).mp hd) w ?_
  intro v hv
  apply e.isEmbedding.injective
  apply hmax _ (hv.map e.continuous)
  have h : e v ∈ Set.range (y.fiberι s) := ⟨v, rfl⟩
  rw [y.range_fiberι] at h
  exact (show y (e v) = s from h).trans hxs.symm

/-- Fix the second input to the section, then extend scalars back to
the varying second input. This composite of pullbacks needs no finiteness. -/
private theorem alongSection (W : Set ↑(pullback y y))
    (dense : ∀ t : Y, Dense ((Subtype.val : {z // pullback.snd y y z = t} →
      ↑(pullback y y)) ⁻¹' W)) (d : Y) :
    Dense ((Subtype.val : {z // pullback.snd y y z = d} → ↑(pullback y y)) ⁻¹'
      ((pullback.fst y y) ⁻¹' ((kA y a ha) ⁻¹' W))) :=
  dense_fibre_of_isPullback y _ _ y (IsPullback.of_hasPullback y y) d _
    (dense_fibre_of_isPullback _ y _ a (isPullback_kA y a ha) (y d) W (dense _))

end Sections

section Transfer

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R)) (i₁ i₂ : SchemeHomOver y y')
  [IsOpenImmersion i₁.val] [IsOpenImmersion i₂.val]

/-- Transport density along an embedding over an injective base map. The
ambient image only needs to contain a dense part of the target fibre. -/
private theorem denseImage {X Z B C : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (p : X → B) (q : Z → C) (e : X → Z) (i : B → C) (he : IsInducing e)
    (hi : Function.Injective i) (comm : ∀ t, q (e t) = i (p t))
    (b : B) (A : Set X) (D : Set Z)
    (inc : ∀ t, q t = i b → t ∈ D → t ∈ Set.range e)
    (hA : Dense ((Subtype.val : {t // p t = b} → X) ⁻¹' A))
    (hD : Dense ((Subtype.val : {t // q t = i b} → Z) ⁻¹' D)) :
    Dense ((Subtype.val : {t // q t = i b} → Z) ⁻¹' (e '' A)) := by
  have rangeDense : DenseIn (Set.range e) {t | q t = i b} := by
    apply (denseIn_setOf_iff _).mpr
    exact hD.mono fun t ht => inc t.val t.property ht
  rw [← denseIn_setOf_iff, DenseIn.image_iff he rangeDense]
  have fibre : e ⁻¹' {t | q t = i b} = {t | p t = b} := by
    ext t
    change q (e t) = i b ↔ p t = b
    rw [comm, hi.eq_iff]
  rw [fibre, denseIn_setOf_iff]
  exact hA

private abbrev OverPoint {X B : Scheme.{u}} (p : X ⟶ B) (A : Set X) (b : B) :=
  Dense ((Subtype.val : {z : X // p z = b} → X) ⁻¹' A)

/-- On a chart the free coordinate only has to meet every generic point
in its fibre. The fixed coordinate is already in the chart. -/
private theorem onFirst {A : Set ↑(pullback y y)} {D : Set ↑(pullback y' y')}
    (h : ∀ t, OverPoint (pullback.fst y y) A t)
    (gen : ∀ p : Y', (∀ q : Y', q ⤳ p → y' q = y' p → q = p) → p ∈ Set.range i₂.val)
    (sub : ch y y' i₁ i₂ '' A ⊆ D) (b : Y) :
    OverPoint (pullback.fst y' y') D (i₁.val b) := by
  have free := dense_fibre_of_isPullback y' _ _ y' (IsPullback.of_hasPullback y' y').flip
    (i₁.val b) _ (dense_of_relative_maxima y' _ gen _)
  refine Dense.mono (Set.preimage_mono sub) (denseImage (pullback.fst y y) (pullback.fst y' y')
    (ch y y' i₁ i₂) i₁.val
    (ch y y' i₁ i₂).isOpenEmbedding.isInducing i₁.val.isOpenEmbedding.injective
    ?_ b A _ ?_ (h b) free)
  · intro t
    rw [← Scheme.Hom.comp_apply, ch_fst, Scheme.Hom.comp_apply]
  · intro t ht hfree
    rw [range_ch]
    exact ⟨⟨b, ht.symm⟩, hfree⟩

private theorem onSecond {A : Set ↑(pullback y y)} {D : Set ↑(pullback y' y')}
    (h : ∀ t, OverPoint (pullback.snd y y) A t)
    (gen : ∀ p : Y', (∀ q : Y', q ⤳ p → y' q = y' p → q = p) → p ∈ Set.range i₁.val)
    (sub : ch y y' i₁ i₂ '' A ⊆ D) (b : Y) :
    OverPoint (pullback.snd y' y') D (i₂.val b) := by
  have free := dense_fibre_of_isPullback y' _ _ y' (IsPullback.of_hasPullback y' y')
    (i₂.val b) _ (dense_of_relative_maxima y' _ gen _)
  refine Dense.mono (Set.preimage_mono sub) (denseImage (pullback.snd y y) (pullback.snd y' y')
    (ch y y' i₁ i₂) i₂.val
    (ch y y' i₁ i₂).isOpenEmbedding.isInducing i₂.val.isOpenEmbedding.injective
    ?_ b A _ ?_ (h b) free)
  · intro t
    rw [← Scheme.Hom.comp_apply, ch_snd, Scheme.Hom.comp_apply]
  · intro t ht hfree
    rw [range_ch]
    exact ⟨hfree, ⟨b, ht.symm⟩⟩

omit [IsOpenImmersion i₁.val] [IsOpenImmersion i₂.val] in
private theorem fromCover (cov : ∀ p : Y', p ∈ Set.range i₁.val ∨ p ∈ Set.range i₂.val)
    {P : Y' → Prop} (left : ∀ b, P (i₁.val b)) (right : ∀ b, P (i₂.val b)) : ∀ p, P p := by
  intro p
  rcases cov p with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact left b
  · exact right b

end Transfer

section Piece2

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)

/-- Pull density back through one open chart and push it forward through
another chart over the same projection. -/
private theorem moveDensity {X Z B : Scheme.{u}} (p : X ⟶ B)
    (i j : Z ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j] (comm : i ≫ p = j ≫ p)
    (b : B) (S : Set X)
    (hi : Dense ((Subtype.val : {x : X // p x = b} → X) ⁻¹' Set.range i))
    (hs : Dense ((Subtype.val : {x : X // p x = b} → X) ⁻¹' S)) :
    Dense ((Subtype.val : {x : X // p x = b} → X) ⁻¹' (i '' (j ⁻¹' S))) := by
  let F : Set X := {x | p x = b}
  have e : i ⁻¹' F = j ⁻¹' F := by
    ext z
    change p (i z) = b ↔ p (j z) = b
    rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply]
  have dense : DenseIn (Set.range i) F := (denseIn_iff_dense_preimage_val _ F).mpr hi
  apply (denseIn_iff_dense_preimage_val _ F).mp
  rw [DenseIn.image_iff i.isOpenEmbedding.isInducing dense, e,
    denseIn_iff_dense_preimage_val]
  exact hs.preimage (j.isOpenEmbedding.isOpenMap.restrictPreimage F)

/-- Two uses of the same transport, once on the domain and once on the
image of multiplication. -/
private theorem translated [IsOpenImmersion (secondMultiplicationChart y U m)]
    (domain : ∀ b, OverPoint (pullback.snd y y) U b)
    (image : ∀ b, OverPoint (pullback.snd y y) (Set.range (secondMultiplicationChart y U m)) b) :
    (∀ b, OverPoint (pullback.snd y y) (Set.range ((V2 y U m a ha).ι ≫ (Ya y U a ha).ι)) b) ∧
    (∀ b, OverPoint (pullback.snd y y)
      (Set.range (θ y U m a ha ≫ secondMultiplicationChart y U m)) b) := by
  have : IsOpenImmersion (Θ y U m a ha) := isOpenImmersion_Θ y U m a ha
  constructor
  · intro b
    rw [range_comp_base, Scheme.Opens.range_ι]
    refine moveDensity (pullback.snd y y) (Ya y U a ha).ι (Θ y U m a ha)
      (Θ_snd y U m a ha).symm b U ?_ (domain b)
    rw [Scheme.Opens.range_ι]
    exact alongSection y a ha U domain b
  · intro b
    have r : Set.range (θ y U m a ha) = U.ι ⁻¹' Set.range (Θ y U m a ha) :=
      Stacks.Hilbert.DoubledLine.range_fst_of_isPullback (isPullback_morphismRestrict
        (Θ y U m a ha) U)
    rw [range_comp_base, r]
    refine moveDensity (pullback.snd y y) (secondMultiplicationChart y U m) U.ι
      (pullback.lift_snd _ _ _) b _ (image b) ?_
    rw [Stacks.Hilbert.DoubledLine.range_fst_of_isPullback (isPullback_Θ y U m a ha),
      Stacks.Hilbert.DoubledLine.range_fst_of_isPullback (isPullback_rho y U m a ha)]
    exact alongSection y a ha _ image b

end Piece2

section Images

variable {R : Type u} [CommRing R] {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
  (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
  {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R))
  (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')

/-- Coordinatewise compatibility sends any parametrized piece of a
product into the corresponding range in the larger product. -/
private theorem patch {X Z : Scheme.{u}} (i j : SchemeHomOver y y')
    (p : X ⟶ pullback y y) (q : Z ⟶ pullback y' y') (w : X ⟶ Z)
    (left : w ≫ q ≫ pullback.fst y' y' = p ≫ pullback.fst y y ≫ i.val)
    (right : w ≫ q ≫ pullback.snd y' y' = p ≫ pullback.snd y y ≫ j.val) :
    ch y y' i j '' Set.range p ⊆ Set.range q := by
  have comm : w ≫ q = p ≫ ch y y' i j := by
    apply pullback.hom_ext
    · rw [Category.assoc, left, Category.assoc, ch_fst]
    · rw [Category.assoc, right, Category.assoc, ch_snd]
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨w x, by rw [← Scheme.Hom.comp_apply, comm, Scheme.Hom.comp_apply]⟩

/-- A single extension of the partial law gives three compatible pairs
of coordinates, obtained by forgetting one entry of its graph. -/
private theorem graphPatches (i j : SchemeHomOver y y')
    (extend : ∃ w : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) (U'.ι ≫ pullback.fst y' y' ≫ y'),
      w.val ≫ U'.ι ≫ pullback.fst y' y' = U.ι ≫ pullback.fst y y ≫ i.val ∧
      w.val ≫ U'.ι ≫ pullback.snd y' y' = U.ι ≫ pullback.snd y y ≫ j.val ∧
      w.val ≫ m'.val = m.val ≫ i.val) :
    ch y y' i j '' (U : Set ↑(pullback y y)) ⊆ (U' : Set ↑(pullback y' y')) ∧
    ch y y' i i '' Set.range (firstMultiplicationChart y U m) ⊆
      Set.range (firstMultiplicationChart y' U' m') ∧
    ch y y' i j '' Set.range (secondMultiplicationChart y U m) ⊆
      Set.range (secondMultiplicationChart y' U' m') := by
  obtain ⟨w, l, r, prod⟩ := extend
  refine ⟨?_, patch y y' i i _ _ w.val ?_ ?_, patch y y' i j _ _ w.val ?_ ?_⟩
  · rw [← Scheme.Opens.range_ι U, ← Scheme.Opens.range_ι U']
    exact patch y y' i j _ _ w.val l r
  · rw [pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc]
    exact l
  · rw [pullback.lift_snd, pullback.lift_snd_assoc]
    exact prod
  · rw [pullback.lift_fst, pullback.lift_fst_assoc]
    exact prod
  · rw [pullback.lift_snd, pullback.lift_snd_assoc, Category.assoc]
    exact r

end Images

end TranslationCharts

open TranslationCharts in
theorem _root_.NeronModelInfra.forall_dense_preimage_fibre_of_forall_exists_comp_eq_glue_translate
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of R))
    [IsSeparated y] [LocallyOfFiniteType y] [QuasiCompact y]
    (U : (pullback y y).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst y y ≫ y) y)
    (hU₁ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.fst y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
    (hU₂ : ∀ x : Y,
      Dense ((Subtype.val : {q : ↑(pullback y y) // (pullback.snd y y).base q = x} → ↑(pullback y
        y)) ⁻¹'
          (U : Set ↑(pullback y y))))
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
    (a : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ y = 𝟙 _)
    {Y' : Scheme.{u}} (y' : Y' ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType y'] [QuasiCompact y']
    (ι τ : SchemeHomOver y y') [IsOpenImmersion ι.val] [IsOpenImmersion τ.val]
    (hcov : ∀ p : Y', p ∈ Set.range ι.val.base ∨ p ∈ Set.range τ.val.base)
    (hιd : ∀ p : Y', (∀ p' : Y',
      p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range ι.val.base)
    (hτd : ∀ p : Y', (∀ p' : Y',
      p' ⤳ p → y'.base p' = y'.base p → p' = p) → p ∈ Set.range τ.val.base)
    (U' : (pullback y' y').Opens) (m' : SchemeHomOver (U'.ι ≫ pullback.fst y' y' ≫ y') y')
    (hext : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫
      pullback.fst y y ≫ y)),
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.val ≫ U'.ι ≫ pullback.fst y' y' = w.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
        w'.val ≫ U'.ι ≫ pullback.snd y' y' = w.val ≫ U.ι ≫ pullback.snd y y ≫ ι.val ∧
        w'.val ≫ m'.val = w.val ≫ m.val ≫ ι.val)
    (hp1 : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (w : SchemeHomOver t (U.ι ≫
      pullback.fst y y ≫ y)),
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.val ≫ U'.ι ≫ pullback.fst y' y' = w.val ≫ U.ι ≫ pullback.fst y y ≫ τ.val ∧
        w'.val ≫ U'.ι ≫ pullback.snd y' y' = w.val ≫ U.ι ≫ pullback.snd y y ≫ ι.val ∧
        w'.val ≫ m'.val = w.val ≫ m.val ≫ τ.val)
    (hp2 : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (d : SchemeHomOver t y)
        (u v : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y)),
      u.val ≫ U.ι ≫ pullback.snd y y = t ≫ a →
      v.val ≫ U.ι ≫ pullback.fst y y = u.val ≫ m.val → v.val ≫ U.ι ≫ pullback.snd y y = d.val →
      ∃ w' : SchemeHomOver t (U'.ι ≫ pullback.fst y' y' ≫ y'),
        w'.val ≫ U'.ι ≫ pullback.fst y' y' = u.val ≫ U.ι ≫ pullback.fst y y ≫ ι.val ∧
        w'.val ≫ U'.ι ≫ pullback.snd y' y' = d.val ≫ τ.val ∧
        w'.val ≫ m'.val = v.val ≫ m.val ≫ ι.val) :
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (U' : Set ↑(pullback y' y')))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (U' : Set ↑(pullback y' y')))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
          ((Category.assoc _ _ _).trans m'.property.symm)).base))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') (U'.ι ≫ pullback.fst y' y') m'.val
          ((Category.assoc _ _ _).trans m'.property.symm)).base))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.fst y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
          (m'.property.trans (by rw [Category.assoc, pullback.condition]))).base))) ∧
    (∀ x, Dense ((Subtype.val : {q : ↑(pullback y' y') // (pullback.snd y' y').base q = x} →
      ↑(pullback y' y')) ⁻¹'
        (Set.range (pullback.lift (f := y') (g := y') m'.val (U'.ι ≫ pullback.snd y' y')
          (m'.property.trans (by rw [Category.assoc, pullback.condition]))).base))) := by
  have : IsOpenImmersion (secondMultiplicationChart y U m) := hΨ
  obtain ⟨leftU, leftΦ, leftΨ⟩ := graphPatches y U m y' U' m' ι ι (by
    simpa only [schemeHomOverId_coe, Category.id_comp] using
      hext _ (schemeHomOverId (U.ι ≫ pullback.fst y y ≫ y)))
  obtain ⟨rightU, rightΦ, rightΨ⟩ := graphPatches y U m y' U' m' τ ι (by
    simpa only [schemeHomOverId_coe, Category.id_comp] using
      hp1 _ (schemeHomOverId (U.ι ≫ pullback.fst y y ≫ y)))
  -- Parametrize the reversed mixed chart by its two composable products.
  let v := (V2 y U m a ha).ι
  let p := v ≫ (Ya y U a ha).ι
  let t := p ≫ pullback.snd y y ≫ y
  have base : t = v ≫ (Ya y U a ha).ι ≫ pullback.fst y y ≫ y := by
    unfold t p
    rw [Category.assoc, pullback.condition]
  let d : SchemeHomOver t y := ⟨p ≫ pullback.snd y y, Category.assoc _ _ _⟩
  let u : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨v ≫ bY y U a ha ≫ la y U a ha, by
      simp only [Category.assoc, la_ι_assoc, kA_fst_assoc, bY_ι_assoc, base]⟩
  let q : SchemeHomOver t (U.ι ≫ pullback.fst y y ≫ y) :=
    ⟨θ y U m a ha, by rw [θ_ι_assoc, Θ_fst_y]; exact base.symm⟩
  obtain ⟨w, l, r, mul⟩ := hp2 t d u q
    (by simp only [u, Category.assoc, la_ι_assoc, kA_snd, bY_ι_assoc, base])
    (by simp only [q, u, v, θ_ι_assoc, Θ_fst, rho, Category.assoc])
    (by simp only [q, d, p, v, θ_ι_assoc, Θ_snd, Category.assoc])
  have mixedU : ch y y' ι τ '' Set.range p ⊆ (U' : Set ↑(pullback y' y')) := by
    rw [← Scheme.Opens.range_ι U']
    refine patch y y' ι τ p U'.ι w.val ?_ ?_
    · simpa only [u, p, Category.assoc, la_ι_assoc, kA_fst_assoc, bY_ι_assoc] using l
    · simpa only [d, Category.assoc] using r
  have mixedΨ : ch y y' ι τ '' Set.range (q.val ≫ secondMultiplicationChart y U m) ⊆
      Set.range (secondMultiplicationChart y' U' m') := by
    refine patch y y' ι τ _ _ w.val ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst_assoc]
      exact mul
    · simpa only [q, d, p, v, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        θ_ι_assoc, Θ_snd_assoc] using r
  obtain ⟨dom, im⟩ := translated y U m a ha hU₂ hΨ₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fromCover y y' ι τ hcov
      (onFirst y y' ι ι hU₁ hιd leftU) (onFirst y y' τ ι hU₁ hιd rightU)
  · exact fromCover y y' ι τ hcov
      (onSecond y y' ι ι hU₂ hιd leftU) (onSecond y y' ι τ dom hιd mixedU)
  · exact fromCover y y' ι τ hcov
      (onFirst y y' ι ι hΦ₁ hιd leftΦ) (onFirst y y' τ τ hΦ₁ hτd rightΦ)
  · exact fromCover y y' ι τ hcov
      (onSecond y y' ι ι hΦ₂ hιd leftΦ) (onSecond y y' τ τ hΦ₂ hτd rightΦ)
  · exact fromCover y y' ι τ hcov
      (onFirst y y' ι ι hΨ₁ hιd leftΨ) (onFirst y y' τ ι hΨ₁ hιd rightΨ)
  · exact fromCover y y' ι τ hcov
      (onSecond y y' ι ι hΨ₂ hιd leftΨ) (onSecond y y' ι τ im hιd mixedΨ)

end
end AbelianVarieties.NOSProofs.GluingFibreDensity
