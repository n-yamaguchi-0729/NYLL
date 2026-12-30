/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeDoubledLineRepresentable
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.NoetherianSpace
public import Nyll.AbelianVarieties.NeronModels.Density
public import Nyll.AbelianVarieties.Geometry.GroupLaw
public import Nyll.AbelianVarieties.NeronModels.DenseOpens
public import Nyll.AbelianVarieties.NeronModels.Descent
public import Nyll.AbelianVarieties.NeronModels.GenericFibre
public import Nyll.AbelianVarieties.NeronModels.ModelCovers
public import Nyll.AbelianVarieties.NeronModels.OpenExtensions
public import Nyll.AbelianVarieties.NeronModels.StalkExtensions
public import Nyll.AbelianVarieties.NeronModels.TranslationCharts
public import Nyll.AbelianVarieties.NeronModels.WeakModel
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.BaseChange
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
import StacksFrontier.Topology.Sober.Generization

/-! # Extension of partial multiplication to a smooth group model -/

@[expose] public section

section
namespace AbelianVarieties.NOSProofs.AssociativityRestriction


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
    Topology

universe u

namespace PartialMultiplication

open NeronModelInfra.DenseSliceLocus (exists_maximal_specializes exists_fibre_maximal)

section Topo

variable {P : Type*} [TopologicalSpace P]

theorem DenseIn.of_subset {S F : Set P} (h : F ⊆ S) : DenseIn S F :=
  fun _ hx => subset_closure ⟨h hx, hx⟩

theorem DenseIn.inter_of_isOpen_left {S T F : Set P} (hS : DenseIn S F) (hT : DenseIn T F)
    (ho : IsOpen S) : DenseIn (S ∩ T) F := by
  rw [denseIn_iff_dense_preimage_val] at hS hT ⊢
  rw [Set.preimage_inter]
  exact hS.inter_of_isOpen_left hT (ho.preimage continuous_subtypeVal)

theorem DenseIn.inter_of_isOpen_right {S T F : Set P} (hS : DenseIn S F) (hT : DenseIn T F)
    (ho : IsOpen T) : DenseIn (S ∩ T) F := by
  rw [Set.inter_comm]; exact hT.inter_of_isOpen_left hS ho

theorem DenseIn.of_forall_exists_specializes {S F : Set P}
    (h : ∀ x ∈ F, ∃ θ ∈ F, θ ∈ S ∧ θ ⤳ x) : DenseIn S F := by
  intro x hx
  rw [mem_closure_iff]
  obtain ⟨y, fy, sy, sp⟩ := h x hx
  exact fun _ op mem => ⟨y, sp.mem_open op mem, sy, fy⟩

theorem DenseIn.image_homeomorph {P' : Type*} [TopologicalSpace P'] (σ : P ≃ₜ P') {S F : Set P}
    (h : DenseIn S F) : DenseIn (σ '' S) (σ '' F) := by
  apply (DenseIn.image_iff σ.isEmbedding.isInducing (F := σ '' F)
    (DenseIn.of_subset (by rw [σ.surjective.range_eq]; exact Set.subset_univ _)) S).mpr
  rwa [Set.preimage_image_eq _ σ.injective]

theorem six_denseIn {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]
    (p₁ p₂ : P → X) (hp₁ : Continuous p₁) (hp₂ : Continuous p₂)
    (ι : W → P) (hι : IsOpenEmbedding ι) (m : W → X) (hm : Continuous m)
    (Φ Ψ : W → P) (hΦ : IsInducing Φ) (hΨ : IsInducing Ψ)
    (hΦ₁ : ∀ w, p₁ (Φ w) = p₁ (ι w)) (hΦ₂ : ∀ w, p₂ (Φ w) = m w)
    (hΨ₁ : ∀ w, p₁ (Ψ w) = m w) (hΨ₂ : ∀ w, p₂ (Ψ w) = p₂ (ι w))
    (X' : Set X) (hX' : IsOpen X') (a : X) (ha : a ∈ X')
    (h₁ : DenseIn (Set.range ι ∩ Set.range Φ ∩ Set.range Ψ) (p₁ ⁻¹' {a}))
    (h₂ : DenseIn (Set.range ι ∩ Set.range Φ ∩ Set.range Ψ) (p₂ ⁻¹' {a}))
    (h₃ : DenseIn (p₂ ⁻¹' X') (p₁ ⁻¹' {a}))
    (h₄ : DenseIn (p₁ ⁻¹' X') (p₂ ⁻¹' {a})) :
    DenseIn (ι '' {w | p₁ (ι w) ∈ X' ∧ p₂ (ι w) ∈ X' ∧ m w ∈ X'}) (p₁ ⁻¹' {a}) ∧
    DenseIn (ι '' {w | p₁ (ι w) ∈ X' ∧ p₂ (ι w) ∈ X' ∧ m w ∈ X'}) (p₂ ⁻¹' {a}) ∧
    DenseIn (Φ '' {w | p₁ (ι w) ∈ X' ∧ p₂ (ι w) ∈ X' ∧ m w ∈ X'}) (p₁ ⁻¹' {a}) ∧
    DenseIn (Φ '' {w | p₁ (ι w) ∈ X' ∧ p₂ (ι w) ∈ X' ∧ m w ∈ X'}) (p₂ ⁻¹' {a}) ∧
    DenseIn (Ψ '' {w | p₁ (ι w) ∈ X' ∧ p₂ (ι w) ∈ X' ∧ m w ∈ X'}) (p₁ ⁻¹' {a}) ∧
    DenseIn (Ψ '' {w | p₁ (ι w) ∈ X' ∧ p₂ (ι w) ∈ X' ∧ m w ∈ X'}) (p₂ ⁻¹' {a}) := by
  let x := p₁ ∘ ι
  let y := p₂ ∘ ι
  let good := x ⁻¹' X' ∩ (y ⁻¹' X' ∩ m ⁻¹' X')
  -- Each pair of the three coordinates occurs in one of the charts.
  -- On a fibre of one coordinate the other two therefore meet X' densely.
  have test {q : W → P} {r s : P → X} {b c : W → X}
      (ind : IsInducing q) (range : DenseIn (Set.range q) (r ⁻¹' {a}))
      (other : DenseIn (s ⁻¹' X') (r ⁻¹' {a})) (cont : Continuous s)
      (first : r ∘ q = b) (second : s ∘ q = c) :
      DenseIn (c ⁻¹' X') (b ⁻¹' {a}) := by
    rw [← first, ← second, Set.preimage_comp, Set.preimage_comp]
    apply (DenseIn.image_iff ind range _).mp
    rw [Set.image_preimage_eq_range_inter]
    exact range.inter_of_isOpen_right other (hX'.preimage cont)
  have fixed (b : W → X) : DenseIn (b ⁻¹' X') (b ⁻¹' {a}) := by
    apply DenseIn.of_subset
    intro w hw
    change b w ∈ X'
    exact (show b w = a from hw).symm ▸ ha
  have combine {F : Set W} (l : DenseIn (x ⁻¹' X') F) (r : DenseIn (y ⁻¹' X') F)
      (t : DenseIn (m ⁻¹' X') F) : DenseIn good F :=
    l.inter_of_isOpen_left (r.inter_of_isOpen_right t (hX'.preimage hm))
      (hX'.preimage (hp₁.comp hι.continuous))
  have onX : DenseIn good (x ⁻¹' {a}) :=
    combine (fixed x) (test hι.isInducing (h₁.mono fun _ h => h.1.1) h₃ hp₂ rfl rfl)
      (test hΦ (h₁.mono fun _ h => h.1.2) h₃ hp₂ (funext hΦ₁) (funext hΦ₂))
  have onY : DenseIn good (y ⁻¹' {a}) :=
    combine (test hι.isInducing (h₂.mono fun _ h => h.1.1) h₄ hp₁ rfl rfl) (fixed y)
      (test hΨ (h₂.mono fun _ h => h.2) h₄ hp₁ (funext hΨ₂) (funext hΨ₁))
  have onM : DenseIn good (m ⁻¹' {a}) :=
    combine (test hΦ (h₂.mono fun _ h => h.1.2) h₄ hp₁ (funext hΦ₂) (funext hΦ₁))
      (test hΨ (h₁.mono fun _ h => h.2) h₃ hp₂ (funext hΨ₁) (funext hΨ₂)) (fixed m)
  have send {q : W → P} {r : P → X} {b : W → X}
      (ind : IsInducing q) (range : DenseIn (Set.range q) (r ⁻¹' {a}))
      (comm : r ∘ q = b) (dense : DenseIn good (b ⁻¹' {a})) :
      DenseIn (q '' good) (r ⁻¹' {a}) := by
    apply (DenseIn.image_iff ind range good).mpr
    rw [← Set.preimage_comp, comm]
    exact dense
  exact ⟨send hι.isInducing (h₁.mono fun _ h => h.1.1) rfl onX,
    send hι.isInducing (h₂.mono fun _ h => h.1.1) rfl onY,
    send hΦ (h₁.mono fun _ h => h.1.2) (funext hΦ₁) onX,
    send hΦ (h₂.mono fun _ h => h.1.2) (funext hΦ₂) onM,
    send hΨ (h₁.mono fun _ h => h.2) (funext hΨ₁) onM,
    send hΨ (h₂.mono fun _ h => h.2) (funext hΨ₂) onY⟩

end Topo

section MaxPts

variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R))

/-- A generic point of the special fibre. -/
def IsMaxSp (x : P) : Prop :=
  p.base x = IsLocalRing.closedPoint R ∧
    ∀ y : P, y ⤳ x → p.base y = IsLocalRing.closedPoint R → y = x

variable {p}

theorem isMaxSp_comp_iff {W : Scheme.{u}} (i : W ⟶ P) [IsOpenImmersion i] (x : W) :
    IsMaxSp (i ≫ p) x ↔ IsMaxSp p (i.base x) := by
  have reflects (y : W) : y ⤳ x ↔ i y ⤳ i x :=
    i.isOpenEmbedding.isInducing.specializes_iff.symm
  unfold IsMaxSp
  refine and_congr_right fun _ => ⟨fun h y hy hclosed => ?_, fun h y hy hclosed => ?_⟩
  · obtain ⟨z, rfl⟩ := hy.mem_open i.isOpenEmbedding.isOpen_range (Set.mem_range_self x)
    exact congrArg (fun z => i z) (h z ((reflects z).mpr hy) hclosed)
  · exact i.isOpenEmbedding.injective (h (i y) ((reflects y).mp hy) hclosed)

theorem IsMaxSp.to_opens (U : P.Opens) {x : P} (hx : IsMaxSp p x) (hxU : x ∈ U) :
    IsMaxSp (U.ι ≫ p) ⟨x, hxU⟩ :=
  (isMaxSp_comp_iff U.ι ⟨x, hxU⟩).mpr hx

end MaxPts

section GenericPoint

variable (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

variable {R K}

theorem range_fst_specGenericFibreInclusion {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of R)) :
    Set.range (pullback.fst p (specGenericFibreInclusion R K)).base = {x | p.base x ≠
      IsLocalRing.closedPoint R} := by
  rw [Scheme.Pullback.range_fst, range_specGenericFibreInclusion]
  rfl

end GenericPoint

section Shear

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- First projection as a morphism over the base. -/
abbrev prj₁ : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.fst f f, rfl⟩

/-- Second projection as a morphism over the base. -/
abbrev prj₂ : SchemeHomOver (pullback.fst f f ≫ f) f := ⟨pullback.snd f f, pullback.condition.symm⟩

local infixr:80 " ≫ₛ " => NeronModelInfra.schemeHomOverComp

/-- Postcomposition by an isomorphism transports relative points. -/
private def transportPoints {S X Y T : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    (a : SchemeHomOver x y) [IsIso a.val] (t : T ⟶ S) :
    SchemeHomOver t x ≃ SchemeHomOver t y where
  toFun u := u ≫ₛ a
  invFun v := v ≫ₛ (⟨inv a.val, by rw [IsIso.inv_comp_eq, a.property]⟩ : SchemeHomOver y x)
  left_inv u := Subtype.ext (by
    change (u.val ≫ a.val) ≫ inv a.val = u.val
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  right_inv v := Subtype.ext (by
    change (v.val ≫ inv a.val) ≫ a.val = v.val
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id])

/-- A point over the base of a product amounts to its two projections. -/
private def splitPoint {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    SchemeHomOver t (pullback.fst f f ≫ f) ≃ SchemeHomOver t f × SchemeHomOver t f where
  toFun u := (u ≫ₛ prj₁ f, u ≫ₛ prj₂ f)
  invFun v := ⟨pairOverBase v.1 v.2, by rw [pairOverBase, pullback.lift_fst_assoc, v.1.property]⟩
  left_inv u := Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
  right_inv v := Prod.ext (Subtype.ext (pullback.lift_fst _ _ _))
    (Subtype.ext (pullback.lift_snd _ _ _))

private theorem isoOnPoints {S X Y : Scheme.{u}} {x : X ⟶ S} {y : Y ⟶ S}
    (a : SchemeHomOver x y)
    (h : ∀ {T : Scheme.{u}} (t : T ⟶ S),
      Function.Bijective (fun u : SchemeHomOver t x => u ≫ₛ a)) : IsIso a.val := by
  obtain ⟨b, hb⟩ := (h y).surjective (schemeHomOverId y)
  change b ≫ₛ a = schemeHomOverId y at hb
  have ha : (a ≫ₛ b) = schemeHomOverId x := by
    apply (h x).injective
    change (a ≫ₛ b) ≫ₛ a = schemeHomOverId x ≫ₛ a
    rw [schemeHomOverComp_assoc, hb, schemeHomOverComp_id_right, schemeHomOverComp_id_left]
  exact ⟨⟨b.val, congrArg Subtype.val ha, congrArg Subtype.val hb⟩⟩

variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (.of K)} (LXK : RelativeGroupLaw K gK)
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]

/-- The coordinates are obtained by commuting the slice adjunction past a product. -/
private def coordinates {T : Scheme.{u}} (t : T ⟶ Spec (.of K)) :
    SchemeHomOver t (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K)) ≃
      SchemeHomOver t gK × SchemeHomOver t gK :=
  let η := specGenericFibreInclusion R K
  let read := (RelativeGroupLaw.baseChangePointEquiv η (f := f) t).symm.trans (transportPoints e t)
  (RelativeGroupLaw.baseChangePointEquiv η (f := pullback.fst f f ≫ f) t).trans
    ((splitPoint f (t ≫ η)).trans (Equiv.prodCongr read read))

private theorem coordinates_apply {T : Scheme.{u}} (t : T ⟶ Spec (.of K))
    (u : SchemeHomOver t (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))) :
    coordinates K f e t u =
      ((u ≫ₛ genericFibreRestrict R K f _ (prj₁ f)) ≫ₛ e,
       (u ≫ₛ genericFibreRestrict R K f _ (prj₂ f)) ≫ₛ e) := by
  let E := RelativeGroupLaw.baseChangePointEquiv (specGenericFibreInclusion R K) (f := f) t
  have coord (a : SchemeHomOver (pullback.fst f f ≫ f) f) :
      (E.symm (RelativeGroupLaw.baseChangePointToBase
        (specGenericFibreInclusion R K) u ≫ₛ a)) ≫ₛ e =
      (u ≫ₛ genericFibreRestrict R K f _ a) ≫ₛ e := by
    apply congrArg (fun z => z ≫ₛ e)
    apply E.injective
    rw [Equiv.apply_symm_apply]
    exact (RelativeGroupLaw.baseChangePointToBase_comp_genericFibreRestrict K a u).symm
  exact Prod.ext (coord (prj₁ f)) (coord (prj₂ f))

/-- Both translations are bijections on pairs over every test scheme. -/
private theorem chartIsos {V : Scheme.{u}} {v : V ⟶ Spec (.of R)}
    (i a b : SchemeHomOver v (pullback.fst f f ≫ f))
    [IsIso (genericFibreRestrict R K _ _ i).val]
    (m : SchemeHomOver v f)
    (rel : MulRel K LXK f e (i ≫ₛ prj₁ f) (i ≫ₛ prj₂ f) m)
    (ax : a.val ≫ pullback.fst f f = i.val ≫ pullback.fst f f)
    (ay : a.val ≫ pullback.snd f f = m.val)
    (bx : b.val ≫ pullback.fst f f = m.val)
    (by' : b.val ≫ pullback.snd f f = i.val ≫ pullback.snd f f) :
    IsIso (genericFibreRestrict R K _ _ a).val ∧ IsIso (genericFibreRestrict R K _ _ b).val := by
  have test {T : Scheme.{u}} (t : T ⟶ Spec (.of K)) :
      Function.Bijective (fun u : SchemeHomOver t (pullback.snd v (specGenericFibreInclusion R K))
        => u ≫ₛ genericFibreRestrict R K _ _ a) ∧
      Function.Bijective (fun u : SchemeHomOver t (pullback.snd v (specGenericFibreInclusion R K))
        => u ≫ₛ genericFibreRestrict R K _ _ b) := by
    let : Group (SchemeHomOver t gK) := LXK.pointGroup t
    let P := SchemeHomOver t gK × SchemeHomOver t gK
    let l : P ≃ P := {
      toFun z := (z.1, z.1 * z.2)
      invFun z := (z.1, z.1⁻¹ * z.2)
      left_inv z := Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv z := Prod.ext rfl (mul_inv_cancel_left _ _) }
    let r : P ≃ P := {
      toFun z := (z.1 * z.2, z.2)
      invFun z := (z.1 * z.2⁻¹, z.2)
      left_inv z := Prod.ext (mul_inv_cancel_right _ _) rfl
      right_inv z := Prod.ext (inv_mul_cancel_right _ _) rfl }
    let C := coordinates K f e t
    let I := (transportPoints (genericFibreRestrict R K _ _ i) t).trans C
    have compare (c : SchemeHomOver v (pullback.fst f f ≫ f)) (d : P ≃ P)
        (law : ∀ u, C (u ≫ₛ genericFibreRestrict R K _ _ c) = d (I u)) :
        Function.Bijective (fun u : SchemeHomOver t
            (pullback.snd v (specGenericFibreInclusion R K)) =>
          u ≫ₛ genericFibreRestrict R K _ _ c) := by
      have eq : (fun u : SchemeHomOver t (pullback.snd v (specGenericFibreInclusion R K)) =>
          u ≫ₛ genericFibreRestrict R K _ _ c) =
          ⇑((I.trans d).trans C.symm) := funext fun u => C.injective
            ((law u).trans (C.apply_symm_apply (d (I u))).symm)
      rw [eq]
      exact Equiv.bijective _
    have pair (u : SchemeHomOver t (pullback.snd v (specGenericFibreInclusion R K)))
        (c : SchemeHomOver v (pullback.fst f f ≫ f)) :
        C (u ≫ₛ genericFibreRestrict R K _ _ c) =
          (u ≫ₛ (genericFibreRestrict R K f _ (c ≫ₛ prj₁ f) ≫ₛ e),
           u ≫ₛ (genericFibreRestrict R K f _ (c ≫ₛ prj₂ f) ≫ₛ e)) := by
      unfold C
      rw [coordinates_apply]
      simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc]
    have prod (u : SchemeHomOver t (pullback.snd v (specGenericFibreInclusion R K))) :
        u ≫ₛ (genericFibreRestrict R K f _ m ≫ₛ e) = (I u).1 * (I u).2 := by
      have formula := rel
      unfold MulRel at formula
      change _ = LXK.mul t (C (u ≫ₛ genericFibreRestrict R K _ _ i)).1
        (C (u ≫ₛ genericFibreRestrict R K _ _ i)).2
      rw [pair, formula, ← grj_comp_eq, LXK.mul_natural]
      rfl
    constructor
    · apply compare a l
      intro u
      rw [pair, show a ≫ₛ prj₁ f = i ≫ₛ prj₁ f from Subtype.ext ax,
        show a ≫ₛ prj₂ f = m from Subtype.ext ay, prod]
      exact Prod.ext (congrArg Prod.fst (pair u i)).symm rfl
    · apply compare b r
      intro u
      rw [pair, show b ≫ₛ prj₁ f = m from Subtype.ext bx,
        show b ≫ₛ prj₂ f = i ≫ₛ prj₂ f from Subtype.ext by', prod]
      exact Prod.ext rfl (congrArg Prod.snd (pair u i)).symm
  exact ⟨isoOnPoints _ (fun t => (test t).1), isoOnPoints _ (fun t => (test t).2)⟩

end Shear

section Pieces

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
variable {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
variable (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)

/-- Inclusion of an open multiplication domain. -/
abbrev incl (U : (pullback f f).Opens) : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) (pullback.fst f
    f ≫ f) :=
  ⟨U.ι, rfl⟩

/-- Multiplication transported to the generic fibre of the model. -/
private def muK [IsIso e.val] : SchemeHomOver
    (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
    (pullback.snd f (specGenericFibreInclusion R K)) :=
  let E := transportPoints e (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
  E.symm (LXK.mul _ (E (genericFibreRestrict R K f _ (prj₁ f)))
    (E (genericFibreRestrict R K f _ (prj₂ f))))

variable {K LXK f e}

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem mulRel_iff_eq_comp_muK [IsIso e.val] {T : Scheme.{u}} {t : T ⟶ Spec (.of R)}
    (w : SchemeHomOver t (pullback.fst f f ≫ f)) (τ : SchemeHomOver t f) :
    MulRel K LXK f e (NeronModelInfra.schemeHomOverComp w (prj₁ f))
      (NeronModelInfra.schemeHomOverComp w (prj₂ f)) τ ↔
      genericFibreRestrict R K f t τ =
        NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K _ t w) (muK K LXK f e) := by
  let E := transportPoints e (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
  have eq : NeronModelInfra.schemeHomOverComp (muK K LXK f e) e =
      LXK.mul _ (E (genericFibreRestrict R K f _ (prj₁ f)))
        (E (genericFibreRestrict R K f _ (prj₂ f))) := E.apply_symm_apply _
  rw [← (transportPoints e (pullback.snd t (specGenericFibreInclusion R K))).injective.eq_iff]
  change MulRel _ _ _ _ _ _ _ ↔ NeronModelInfra.schemeHomOverComp _ e =
    NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp _ _) e
  rw [schemeHomOverComp_assoc, eq, ← grj_comp_eq _ (LXK.mul _ _ _), LXK.mul_natural]
  unfold MulRel
  simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc]
  rfl

end Pieces

end PartialMultiplication

end
end AbelianVarieties.NOSProofs.AssociativityRestriction

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology

universe u

noncomputable section

open AbelianVarieties.NOSProofs
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication

/-- The generic fibre of a chart agrees with multiplication in the chosen order. -/
abbrev DisplaysGenericProduct {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    (U : (pullback f f).Opens) (m : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f)
    (a b : SchemeHomOver (pullback.fst f f ≫ f) f) : Prop :=
  (schemeHomOverComp (genericFibreRestrict R K f (U.ι ≫ pullback.fst f f ≫ f) m) e).val =
    pullback.map (U.ι ≫ pullback.fst f f ≫ f) (specGenericFibreInclusion R K)
        (pullback.fst f f ≫ f) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
        (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
      (LXK.mul (pullback.snd (pullback.fst f f ≫ f) (specGenericFibreInclusion R K))
        (schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) a) e)
        (schemeHomOverComp (genericFibreRestrict R K f (pullback.fst f f ≫ f) b) e)).val

theorem exists_opens_forall_dense_preimage_fibre_of_isOpenImmersion_lift_mul
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f)
    (hW₁ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W)
    (hW₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ W)
    (hmK : DisplaysGenericProduct K LXK f e W m (prj₁ f) (prj₂ f))
    (hΦ : IsOpenImmersion (firstMultiplicationChart f W m))
    (hΦ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (firstMultiplicationChart f W m).base)
    (hΨ : IsOpenImmersion (secondMultiplicationChart f W m))
    (hΨ₂ : ∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = p) →
      p ∈ Set.range (secondMultiplicationChart f W m).base) :
    ∃ (X' : X.Opens) (U : (pullback f f).Opens) (hUW : U ≤ W),
      (∀ x : X, f.base x ≠ IsLocalRing.closedPoint R → x ∈ X') ∧
      (∀ x : X, f.base x = IsLocalRing.closedPoint R →
        (∀ y : X, y ⤳ x → f.base y = IsLocalRing.closedPoint R → y = x) → x ∈ X') ∧
      (∀ q : ↑(pullback f f), (pullback.fst f f ≫ f).base q ≠ IsLocalRing.closedPoint R → q ∈ U) ∧
      (∀ (q : ↑(pullback f f)) (hq : q ∈ U), (pullback.fst f f).base q ∈ X' ∧ (pullback.snd f
        f).base q ∈ X' ∧
        m.val.base ⟨q, hUW hq⟩ ∈ X') ∧
      (∀ x : X, x ∈ X' →
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            (U : Set ↑(pullback f f))) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) (W.ι ≫ pullback.fst f f) m.val
            ((Category.assoc _ _ _).trans m.property.symm)).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.fst f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
            (m.property.trans
              (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U})) ∧
        Dense ((Subtype.val : {q : ↑(pullback f f) // (pullback.snd f f).base q = x} → ↑(pullback f
          f)) ⁻¹'
            ((pullback.lift (f := f) (g := f) m.val (W.ι ≫ pullback.snd f f)
            (m.property.trans
              (by rw [Category.assoc, pullback.condition]))).base '' {w | W.ι.base w ∈ U}))) := by
  let p := pullback.fst f f ≫ f
  let η := specGenericFibreInclusion R K
  let A := firstMultiplicationChart f W m
  let B := secondMultiplicationChart f W m
  have : IsOpenImmersion A := hΦ
  have : IsOpenImmersion B := hΨ
  have ax : A ≫ pullback.fst f f = W.ι ≫ pullback.fst f f := pullback.lift_fst _ _ _
  have ay : A ≫ pullback.snd f f = m.val := pullback.lift_snd _ _ _
  have bx : B ≫ pullback.fst f f = m.val := pullback.lift_fst _ _ _
  have by' : B ≫ pullback.snd f f = W.ι ≫ pullback.snd f f := pullback.lift_snd _ _ _
  let a : SchemeHomOver (W.ι ≫ p) p := ⟨A, by unfold p; rw [reassoc_of% ax]⟩
  let b : SchemeHomOver (W.ι ≫ p) p := ⟨B, by unfold p; rw [reassoc_of% bx, m.property]⟩
  have : IsOpenImmersion (incl f W).val := inferInstanceAs (IsOpenImmersion W.ι)
  have : IsIso (genericFibreRestrict R K p _ (incl f W)).val :=
    isIso_genericFibreRestrict_of_covers_generic K (incl f W) fun q hq => ⟨⟨q, hW₁ q hq⟩, rfl⟩
  obtain ⟨isoA, isoB⟩ := chartIsos K f LXK e (incl f W) a b m
    ((mulRel_iff_display W m (prj₁ f) (prj₂ f)).mpr hmK) ax ay bx by'
  have covers (c : SchemeHomOver (W.ι ≫ p) p)
      (iso : IsIso (genericFibreRestrict R K p _ c).val) (q : ↑(pullback f f))
      (hq : p q ≠ IsLocalRing.closedPoint R) : q ∈ Set.range c.val := by
    have mem : q ∈ Set.range (pullback.fst p η) := by
      rw [range_fst_specGenericFibreInclusion]
      exact hq
    obtain ⟨z, rfl⟩ := mem
    obtain ⟨w, rfl⟩ := (Scheme.homeoOfIso (asIso (genericFibreRestrict R K p _ c).val)).surjective z
    exact ⟨pullback.fst (W.ι ≫ p) η w, congrArg
      (fun k : pullback (W.ι ≫ p) η ⟶ pullback f f => k w)
      (genericFibreRestrict_coe_comp_fst R K p _ c).symm⟩
  -- Symmetrize before taking the open locus. One application of the
  -- dense-slice theorem now controls the two projections simultaneously.
  let s := (pullbackSymmetry f f).hom
  have sp : s ≫ p = p := by unfold p; rw [pullbackSymmetry_hom_comp_fst_assoc, pullback.condition]
  let Z := W ⊓ A.opensRange ⊓ B.opensRange
  let L := Z ⊓ (s ⁻¹ᵁ Z)
  have component (q : ↑(pullback f f)) (hq : IsMaxSp p q) : q ∈ Z :=
    ⟨⟨hW₂ q hq.1 hq.2, hΦ₂ q hq.1 hq.2⟩, hΨ₂ q hq.1 hq.2⟩
  have gen (q : ↑(pullback f f)) (hq : p q ≠ IsLocalRing.closedPoint R) : q ∈ Z :=
    ⟨⟨hW₁ q hq, covers a isoA q hq⟩, covers b isoB q hq⟩
  let F (x : X) := {q : ↑(pullback f f) | pullback.fst f f q = x}
  let G : Set X := {x | DenseIn (L : Set ↑(pullback f f)) (F x)}
  let V : X.Opens := ⟨interior G, isOpen_interior⟩
  have generic : ∀ x : X, f x ≠ IsLocalRing.closedPoint R → x ∈ V := by
    have op := ((IsLocalRing.isClosed_singleton_closedPoint R).preimage f.continuous).isOpen_compl
    suffices sub : (f ⁻¹' {IsLocalRing.closedPoint R})ᶜ ⊆ G from
      fun _ hx => interior_maximal sub op hx
    intro x hx
    apply DenseIn.of_subset
    intro q hq
    have h : p q ≠ IsLocalRing.closedPoint R :=
      fun he => hx ((congrArg (fun y => f y) (show pullback.fst f f q = x from hq)).symm.trans he)
    exact ⟨gen q h, gen (s q) (by change (s ≫ p) q ≠ _; rw [sp]; exact h)⟩
  have special (x : X) (hx : IsMaxSp f x) : x ∈ V := by
    obtain ⟨N, mem, dense⟩ :=
      exists_mem_opens_forall_dense_preimage_fst_of_forall_maximal_mem f L
        (fun q h k => ⟨component q ⟨h, k⟩, component (s q) ((isMaxSp_comp_iff s q).mp
          (by rw [sp]; exact ⟨h, k⟩))⟩) x hx.1 hx.2
    refine interior_maximal ?_ N.is_open' mem
    intro y hy
    by_cases h : f y = IsLocalRing.closedPoint R
    · exact (denseIn_setOf_iff (p := fun q => pullback.fst f f q = y) _).mpr (dense y hy h)
    · exact interior_subset (show y ∈ interior G from generic y h)
  have denseV (x : X) : Dense ((Subtype.val : {y : X // f y = f x} → X) ⁻¹' (V : Set X)) := by
    apply (denseIn_setOf_iff _).mp
    apply DenseIn.of_forall_exists_specializes
    intro y hy
    obtain ⟨z, hz, zy, maximal⟩ := DenseSliceLocus.exists_fibre_maximal f y
    refine ⟨z, hz.trans hy, ?_, zy⟩
    by_cases h : f z = IsLocalRing.closedPoint R
    · exact special z ⟨h, fun u uz hu => maximal u (hu.trans (h.symm.trans hz)) uz⟩
    · exact generic z h
  let C := ((W.ι ≫ pullback.fst f f) ⁻¹ᵁ V) ⊓
    (((W.ι ≫ pullback.snd f f) ⁻¹ᵁ V) ⊓ (m.val ⁻¹ᵁ V))
  let U := W.ι ''ᵁ C
  have sub : U ≤ W := by rintro _ ⟨w, _, rfl⟩; exact w.property
  refine ⟨V, U, sub, generic, fun x h k => special x ⟨h, k⟩, ?_, ?_, ?_⟩
  · intro q hq
    let w : (W : Scheme.{u}) := ⟨q, hW₁ q hq⟩
    refine ⟨w, ⟨generic _ hq, generic _ ?_, generic _ ?_⟩, rfl⟩
    · change (pullback.snd f f ≫ f) q ≠ _
      rw [← pullback.condition]
      exact hq
    · change (m.val ≫ f) w ≠ _
      rw [m.property]
      exact hq
  · rintro _ ⟨w, hw, rfl⟩
    exact hw
  · intro x hx
    have d : DenseIn (L : Set ↑(pullback f f)) (F x) :=
      interior_subset (show x ∈ interior G from hx)
    let σ := Scheme.homeoOfIso (pullbackSymmetry f f)
    have sw : σ '' F x = {q | pullback.snd f f q = x} := by
      ext q
      constructor
      · rintro ⟨z,hz,rfl⟩
        change (s ≫ pullback.snd f f) z = x
        rw [pullbackSymmetry_hom_comp_snd]
        exact hz
      · intro hq
        refine ⟨σ.symm q, ?_, σ.apply_symm_apply q⟩
        change (s ≫ pullback.fst f f) q = x
        rw [pullbackSymmetry_hom_comp_fst]
        exact hq
    have d' := d.image_homeomorph σ
    rw [sw] at d'
    have ranges : Set.range W.ι.base ∩ Set.range A.base ∩ Set.range B.base = (Z : Set _) := by
      rw [Scheme.Opens.range_ι]
      rfl
    have left := DensityBaseChange.FibreDensity.dense_fibre_of_isPullback _ _ _ _
      (IsPullback.of_hasPullback f f).flip x _ (denseV x)
    have right := DensityBaseChange.FibreDensity.dense_fibre_of_isPullback _ _ _ _
      (IsPullback.of_hasPullback f f) x _ (denseV x)
    obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆⟩ := six_denseIn (P := ↑(pullback f f)) (X := ↑X) (W := ↑W)
      (pullback.fst f f).base (pullback.snd f f).base
      (pullback.fst f f).continuous (pullback.snd f f).continuous W.ι.base W.ι.isOpenEmbedding
      m.val.base m.val.continuous A.base B.base A.isOpenEmbedding.isInducing
      B.isOpenEmbedding.isInducing
      (fun w => congrArg (fun k : (W : Scheme.{u}) ⟶ X => k w) ax)
      (fun w => congrArg (fun k : (W : Scheme.{u}) ⟶ X => k w) ay)
      (fun w => congrArg (fun k : (W : Scheme.{u}) ⟶ X => k w) bx)
      (fun w => congrArg (fun k : (W : Scheme.{u}) ⟶ X => k w) by')
      V V.is_open' x hx (by rw [ranges]; exact d.mono fun _ h => h.1)
      (by rw [ranges]; exact d'.mono (by rintro _ ⟨q,hq,rfl⟩; exact hq.2))
      ((denseIn_setOf_iff _).mpr left) ((denseIn_setOf_iff _).mpr right)
    have cut : {w : ↑W | W.ι.base w ∈ U} = (C : Set ↑W) :=
      Set.preimage_image_eq _ W.ι.isOpenEmbedding.injective
    rw [cut]
    exact ⟨(denseIn_setOf_iff _).mp d₁, (denseIn_setOf_iff _).mp d₂,
      (denseIn_setOf_iff _).mp d₃, (denseIn_setOf_iff _).mp d₄,
      (denseIn_setOf_iff _).mp d₅, (denseIn_setOf_iff _).mp d₆⟩

end
end NeronModelInfra
end

section


namespace AbelianVarieties.NOSProofs.AssociativityRestriction


noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace PartialMultiplication

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The open where a map is locally an open immersion, with no
global injectivity condition on the map. -/
private def chartDomain {X Y : Scheme.{u}} (a : X ⟶ Y) : X.Opens :=
  ⟨{x | ∃ (U : Scheme.{u}) (i : U ⟶ X), IsOpenImmersion i ∧
      IsOpenImmersion (i ≫ a) ∧ x ∈ Set.range i}, by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U, i, hi, ha, mem⟩
    exact Filter.mem_of_superset (i.isOpenEmbedding.isOpen_range.mem_nhds mem)
      (fun y hy => ⟨U, i, hi, ha, hy⟩)⟩

omit [IsDiscreteValuationRing R] in
/-- Two open charts over the same target agree on the fibre product
if the map is already monic over the generic point. Flatness of the
overlap and separatedness of X suffice. -/
private theorem identifyCharts {X Y U V : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) [Flat x] [IsSeparated x] (y : Y ⟶ Spec (.of R))
    (a : X ⟶ Y) («over» : a ≫ y = x)
    [Mono (pullback.fst x (specGenericFibreInclusion R K) ≫ a)]
    (i : U ⟶ X) (j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    [IsOpenImmersion (i ≫ a)] [IsOpenImmersion (j ≫ a)]
    (u : U) (v : V) (eq : a (i u) = a (j v)) : i u = j v := by
  let l := pullback.fst (i ≫ a) (j ≫ a)
  let r := pullback.snd (i ≫ a) (j ≫ a)
  obtain ⟨w, wu, wv⟩ := Scheme.Pullback.exists_preimage_pullback (f := i ≫ a) (g := j ≫ a) u v eq
  have comm : (l ≫ i) ≫ a = (r ≫ j) ≫ a := by
    rw [Category.assoc, Category.assoc]
    exact pullback.condition
  let t := (l ≫ i) ≫ x
  let left : SchemeHomOver t x := ⟨l ≫ i, rfl⟩
  let right : SchemeHomOver t x := ⟨r ≫ j, by
    unfold t
    rw [← «over», ← Category.assoc (r ≫ j), ← Category.assoc (l ≫ i), comm]⟩
  have agree : left = right := by
    apply genericFibreRestrict_injective_of_flat_of_isSeparated R K x t
    apply Subtype.ext
    rw [← cancel_mono (pullback.fst x (specGenericFibreInclusion R K) ≫ a),
      ← Category.assoc, ← Category.assoc (genericFibreRestrict R K x t right).val,
      genericFibreRestrict_coe_comp_fst, genericFibreRestrict_coe_comp_fst, Category.assoc,
      Category.assoc (pullback.fst t _) right.val]
    exact congrArg (pullback.fst t (specGenericFibreInclusion R K) ≫ ·) comm
  rw [← wu, ← wv]
  exact congrArg (fun b : SchemeHomOver t x => b.val w) agree

omit [IsDiscreteValuationRing R] in
private theorem openOnDomain {X Y W : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) [Flat x] [IsSeparated x] (y : Y ⟶ Spec (.of R))
    (a : X ⟶ Y) («over» : a ≫ y = x)
    [IsOpenImmersion (pullback.fst x (specGenericFibreInclusion R K) ≫ a)]
    (cut : W ⟶ X) [IsOpenImmersion cut] (good : ∀ w : W, cut w ∈ chartDomain a) :
    IsOpenImmersion (cut ≫ a) := by
  refine IsOpenImmersion.of_forall_source_exists (cut ≫ a) ?_ ?_
  · intro w w' eq
    obtain ⟨U, i, hi, hi', u, hu⟩ := good w
    obtain ⟨V, j, hj, hj', v, hv⟩ := good w'
    apply cut.isOpenEmbedding.injective
    rw [← hu, ← hv]
    exact identifyCharts K x y a «over» i j u v (by rw [hu, hv]; exact eq)
  · intro w
    obtain ⟨U, i, hi, hi', u, hu⟩ := good w
    obtain ⟨b, hb, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := cut) (g := i) w u hu.symm
    refine ⟨_, pullback.fst cut i, inferInstance, ⟨b, hb⟩, ?_⟩
    rw [pullback.condition_assoc]
    infer_instance

/-- An open self-correspondence defined at every component permutes
the generic points of the special fibre. -/
private theorem coversComponents {X : Scheme.{u}} (p : X ⟶ Spec (.of R))
    [Smooth p] [LocallyOfFiniteType p] [QuasiCompact p]
    {W : X.Opens} (all : ∀ x, IsMaxSp p x → x ∈ W)
    (a : (W : Scheme.{u}) ⟶ X) [IsOpenImmersion a] («over» : a ≫ p = W.ι ≫ p) :
    ∀ x, IsMaxSp p x → x ∈ Set.range a := by
  let F := {x : X // IsMaxSp p x}
  have : Finite F :=
    (finite_maximal_specialFibre_and_existsUnique_specializes_and_exists_opens p).1.to_subtype
  let lift (x : F) : (W : Scheme.{u}) := ⟨x.val, all x.val x.property⟩
  have preserves (x : F) : IsMaxSp p (a (lift x)) := by
    rw [← isMaxSp_comp_iff a, «over»]
    exact x.property.to_opens W _
  let action : F → F := fun x => ⟨_, preserves x⟩
  have inj : Function.Injective action := by
    intro u v eq
    exact Subtype.ext (congrArg W.ι (a.isOpenEmbedding.injective (congrArg Subtype.val eq)))
  intro x hx
  obtain ⟨u, h⟩ := Finite.surjective_of_injective inj ⟨x, hx⟩
  exact ⟨lift u, congrArg Subtype.val h⟩

omit [IsDiscreteValuationRing R] in
/-- Compare a parametrized translation with the common partial product
on their fibre product. The input parametrization may exchange the factors. -/
private theorem overlap {X Y T : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [IsSeparated f]
    {g : Y ⟶ Spec (.of K)} (L : RelativeGroupLaw K g)
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) g) [IsIso e.val]
    (V : (pullback f f).Opens) (v : SchemeHomOver (V.ι ≫ pullback.fst f f ≫ f) f)
    (hv : MulRel K L f e (NeronModelInfra.schemeHomOverComp (incl f V) (prj₁ f))
      (NeronModelInfra.schemeHomOverComp (incl f V) (prj₂ f)) v)
    {t : T ⟶ Spec (.of R)} (i : SchemeHomOver t (pullback.fst f f ≫ f)) [IsOpenImmersion i.val]
    (a : SchemeHomOver t f)
    (ha : MulRel K L f e (NeronModelInfra.schemeHomOverComp i (prj₁ f))
      (NeronModelInfra.schemeHomOverComp i (prj₂ f)) a)
    (θ : (V : Scheme.{u}) ⟶ pullback f f) (ψ : T ⟶ pullback f f) [IsOpenImmersion ψ]
    (matchCharts : ∀ {Z : Scheme.{u}} (b : Z ⟶ V) (c : Z ⟶ T),
      b ≫ V.ι = c ≫ i.val → b ≫ v.val = c ≫ a.val → b ≫ θ = c ≫ ψ)
    (x : (V : Scheme.{u})) (mem : V.ι x ∈ Set.range i.val) : x ∈ chartDomain θ := by
  let b := pullback.fst V.ι i.val
  let c := pullback.snd V.ι i.val
  have eq : b ≫ V.ι = c ≫ i.val := pullback.condition
  let r := b ≫ V.ι ≫ pullback.fst f f ≫ f
  let B : SchemeHomOver r (V.ι ≫ pullback.fst f f ≫ f) := ⟨b, rfl⟩
  let C : SchemeHomOver r t := ⟨c, by unfold r; rw [reassoc_of% eq, i.property]⟩
  have same : NeronModelInfra.schemeHomOverComp B (incl f V) =
      NeronModelInfra.schemeHomOverComp C i := Subtype.ext eq
  have h := hv.comp B
  have k := ha.comp C
  simp only [← schemeHomOverComp_assoc, same] at h k
  have cmp := genericFibreRestrict_injective_of_flat_of_isSeparated R K f r
    (comp_e_injective (e := e) (h.trans k.symm))
  refine ⟨_, b, inferInstance, ?_, ?_⟩
  · rw [matchCharts b c eq (congrArg Subtype.val cmp)]
    infer_instance
  · change x ∈ Set.range (pullback.fst V.ι i.val)
    rw [Scheme.Pullback.range_fst]
    exact mem

end PartialMultiplication

end
end AbelianVarieties.NOSProofs.AssociativityRestriction

namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian Topology

universe u

noncomputable section

open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication

theorem exists_partial_multiplication_of_translation_charts
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.val]
    (hL : ∀ (η : ↑(pullback f f)), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion (firstMultiplicationChart f U τ) ∧
        DisplaysGenericProduct K LXK f e U τ (prj₁ f) (prj₂ f))
    (hR : ∀ (η : ↑(pullback f f)), (pullback.fst f f ≫ f).base η = IsLocalRing.closedPoint R →
      (∀ y : ↑(pullback f f), y ⤳ η → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R → y
        = η) →
      ∃ (U : (pullback f f).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst f f ≫ f) f),
        IsOpenImmersion (firstMultiplicationChart f U τ) ∧
        DisplaysGenericProduct K LXK f e U τ (prj₂ f) (prj₁ f)) :
    ∃ (W : (pullback f f).Opens) (m : SchemeHomOver (W.ι ≫ pullback.fst f f ≫ f) f),
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p ≠ IsLocalRing.closedPoint R → p ∈ W) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ W) ∧
      DisplaysGenericProduct K LXK f e W m (prj₁ f) (prj₂ f) ∧
      IsOpenImmersion (firstMultiplicationChart f W m) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ Set.range (firstMultiplicationChart f W m).base) ∧
      IsOpenImmersion (secondMultiplicationChart f W m) ∧
      (∀ p : ↑(pullback f f), (pullback.fst f f ≫ f).base p = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback f f), y ⤳ p → (pullback.fst f f ≫ f).base y = IsLocalRing.closedPoint R →
          y = p) →
        p ∈ Set.range (secondMultiplicationChart f W m).base) := by
  let p := pullback.fst f f ≫ f
  let j := specGenericFibreInclusion R K
  -- First extend just the law. Both invertibility conditions will be
  -- imposed afterwards, independently of the choice of extension.
  obtain ⟨V, v, generic, meets, rule⟩ :=
    exists_opens_extension_of_forall_nhds_extension R K f p (muK K LXK f e) (by
      intro x closed maximal
      obtain ⟨U, hx, a, _, mul⟩ := hL x closed maximal
      have rel := (mulRel_iff_display (K := K) (LXK := LXK) (e := e) U a (prj₁ f) (prj₂ f)).mpr mul
      refine ⟨U, hx, a, ?_⟩
      rw [(mulRel_iff_eq_comp_muK (incl f U) a).mp rel, NeronModelInfra.schemeHomOverComp_coe,
        genericFibreRestrict_coe_eq_pullbackMap _ _ (incl f U) (Category.comp_id _)
          ((Category.comp_id _).trans (Category.id_comp _).symm)])
  let I := genericFibreRestrict R K p (V.ι ≫ p) (incl f V)
  have : IsOpenImmersion (incl f V).val := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsIso I.val :=
    isIso_genericFibreRestrict_of_covers_generic K (incl f V) fun x hx => ⟨⟨x, generic x hx⟩, rfl⟩
  have mul : genericFibreRestrict R K f _ v =
      NeronModelInfra.schemeHomOverComp I (muK K LXK f e) := by
    apply Subtype.ext
    unfold I
    rw [NeronModelInfra.schemeHomOverComp_coe,
      genericFibreRestrict_coe_eq_pullbackMap _ _ (incl f V) (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)]
    exact rule
  have rel := (mulRel_iff_eq_comp_muK (K := K) (LXK := LXK) (e := e) (incl f V) v).mpr mul
  let A := firstMultiplicationChart f V v
  let B := secondMultiplicationChart f V v
  have ax : A ≫ pullback.fst f f = V.ι ≫ pullback.fst f f := pullback.lift_fst _ _ _
  have ay : A ≫ pullback.snd f f = v.val := pullback.lift_snd _ _ _
  have bx : B ≫ pullback.fst f f = v.val := pullback.lift_fst _ _ _
  have by' : B ≫ pullback.snd f f = V.ι ≫ pullback.snd f f := pullback.lift_snd _ _ _
  have ap : A ≫ p = V.ι ≫ p := by unfold p; rw [reassoc_of% ax]
  have bp : B ≫ p = V.ι ≫ p := by unfold p; rw [reassoc_of% bx, v.property]
  let α : SchemeHomOver (V.ι ≫ p) p := ⟨A, ap⟩
  let β : SchemeHomOver (V.ι ≫ p) p := ⟨B, bp⟩
  obtain ⟨left, right⟩ := chartIsos K f LXK e (incl f V) α β v rel ax ay bx by'
  let π := pullback.fst (V.ι ≫ p) j
  have : IsOpenImmersion (π ≫ A) := by
    change IsOpenImmersion (pullback.fst (V.ι ≫ p) (specGenericFibreInclusion R K) ≫ α.val)
    rw [← genericFibreRestrict_coe_comp_fst R K p _ α]
    infer_instance
  have : IsOpenImmersion (π ≫ B) := by
    change IsOpenImmersion (pullback.fst (V.ι ≫ p) (specGenericFibreInclusion R K) ≫ β.val)
    rw [← genericFibreRestrict_coe_comp_fst R K p _ β]
    infer_instance
  let D := chartDomain A ⊓ chartDomain B
  let W := V.ι ''ᵁ D
  have sub : W ≤ V := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have gen : ∀ x, p x ≠ IsLocalRing.closedPoint R → x ∈ W := by
    intro x hx
    let u : (V : Scheme.{u}) := ⟨x, generic x hx⟩
    have mem : u ∈ Set.range π := by
      rw [range_fst_specGenericFibreInclusion]
      exact hx
    exact ⟨u, ⟨⟨_, π, inferInstance, inferInstance, mem⟩,
      ⟨_, π, inferInstance, inferInstance, mem⟩⟩, rfl⟩
  have all : ∀ x, IsMaxSp p x → x ∈ W := by
    intro x hx
    let F : Set ↑(pullback f f) := {y | p y = IsLocalRing.closedPoint R}
    have closed : IsClosed F := (IsLocalRing.isClosed_singleton_closedPoint R).preimage p.continuous
    have : QuasiSober F := closed.isClosedEmbedding_subtypeVal.quasiSober
    have genericPt : (⟨x, hx.1⟩ : F) ∈ genericPoints F :=
      TopologicalSpace.mem_genericPoints_of_forall_specializes_eq fun y hy =>
        Subtype.ext (hx.2 y.val (hy.map continuous_subtypeVal) y.property)
    obtain ⟨y, hy, hyV⟩ := meets _ genericPt
    have hxV : x ∈ V :=
      ((isGenericPoint_closure.specializes hy).map continuous_subtypeVal).mem_open V.is_open' hyV
    let w : (V : Scheme.{u}) := ⟨x, hxV⟩
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨U, hxU, a, oi, formula⟩ := hL x hx.1 hx.2
      have : IsOpenImmersion (firstMultiplicationChart f U a) := oi
      have : IsOpenImmersion (incl f U).val := inferInstanceAs (IsOpenImmersion U.ι)
      refine overlap K f LXK e V v rel (incl f U) a
        ((mulRel_iff_display U a (prj₁ f) (prj₂ f)).mpr formula) A
        (firstMultiplicationChart f U a) ?_ w ⟨⟨x, hxU⟩, rfl⟩
      intro Z b c eq prod
      change b ≫ V.ι = c ≫ U.ι at eq
      apply pullback.hom_ext
      · rw [Category.assoc, ax, Category.assoc, pullback.lift_fst, reassoc_of% eq]
      · rw [Category.assoc, ay, Category.assoc, pullback.lift_snd, prod]
    · let s := (pullbackSymmetry f f).hom
      have sp : s ≫ p = p := by
        unfold p
        rw [pullbackSymmetry_hom_comp_fst_assoc, pullback.condition]
      have swap : IsMaxSp p (s x) := (isMaxSp_comp_iff s x).mp (by rw [sp]; exact hx)
      obtain ⟨U, hxU, a, oi, formula⟩ := hR _ swap.1 swap.2
      let i : SchemeHomOver (U.ι ≫ p) p := ⟨U.ι ≫ s, by rw [Category.assoc, sp]⟩
      have : IsOpenImmersion i.val := inferInstanceAs (IsOpenImmersion (U.ι ≫ s))
      have : IsOpenImmersion (firstMultiplicationChart f U a) := oi
      have fst : NeronModelInfra.schemeHomOverComp i (prj₁ f) =
          NeronModelInfra.schemeHomOverComp (incl f U) (prj₂ f) :=
        Subtype.ext (by
          change (U.ι ≫ s) ≫ pullback.fst f f = U.ι ≫ pullback.snd f f
          rw [Category.assoc, pullbackSymmetry_hom_comp_fst])
      have snd : NeronModelInfra.schemeHomOverComp i (prj₂ f) =
          NeronModelInfra.schemeHomOverComp (incl f U) (prj₁ f) :=
        Subtype.ext (by
          change (U.ι ≫ s) ≫ pullback.snd f f = U.ι ≫ pullback.fst f f
          rw [Category.assoc, pullbackSymmetry_hom_comp_snd])
      refine overlap K f LXK e V v rel i a ?_ B (firstMultiplicationChart f U a ≫ s) ?_ w ?_
      · rw [fst, snd]
        exact (mulRel_iff_display U a (prj₂ f) (prj₁ f)).mpr formula
      · intro Z b c eq prod
        change b ≫ V.ι = c ≫ U.ι ≫ s at eq
        apply pullback.hom_ext
        · rw [Category.assoc, bx, Category.assoc, Category.assoc,
            pullbackSymmetry_hom_comp_fst, pullback.lift_snd, prod]
        · rw [Category.assoc, by', Category.assoc, Category.assoc,
            pullbackSymmetry_hom_comp_snd, pullback.lift_fst, reassoc_of% eq,
            pullbackSymmetry_hom_comp_snd]
      · refine ⟨⟨s x, hxU⟩, ?_⟩
        change (s ≫ s) x = x
        have inv : s ≫ s = 𝟙 _ := (pullbackSymmetry f f).hom_inv_id
        exact congrArg (fun a : pullback f f ⟶ pullback f f => a x) inv
  let cut := (pullback f f).homOfLE sub
  have inside : ∀ w : (W : Scheme.{u}), cut w ∈ D := by
    intro w
    obtain ⟨x, hx, eq⟩ := w.property
    have id : x = cut w := V.ι.isOpenEmbedding.injective
      (eq.trans (congrArg (fun h : (W : Scheme.{u}) ⟶ pullback f f => h w)
        ((pullback f f).homOfLE_ι sub).symm))
    exact id ▸ hx
  let k : SchemeHomOver (W.ι ≫ p) (V.ι ≫ p) := ⟨cut, by rw [Scheme.homOfLE_ι_assoc]⟩
  let m := NeronModelInfra.schemeHomOverComp k v
  have ruleW := rel.comp k
  have ki : NeronModelInfra.schemeHomOverComp k (incl f V) = incl f W :=
    Subtype.ext ((pullback f f).homOfLE_ι sub)
  simp only [← schemeHomOverComp_assoc, ki] at ruleW
  have first : IsOpenImmersion (firstMultiplicationChart f W m) := by
    have fact : firstMultiplicationChart f W m = cut ≫ A := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, ax, Scheme.homOfLE_ι_assoc]
      · rw [pullback.lift_snd, Category.assoc, ay]
        rfl
    rw [fact]
    exact openOnDomain K _ p A ap cut (fun w => (inside w).1)
  have second : IsOpenImmersion (secondMultiplicationChart f W m) := by
    have fact : secondMultiplicationChart f W m = cut ≫ B := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc, bx]
        rfl
      · rw [pullback.lift_snd, Category.assoc, by', Scheme.homOfLE_ι_assoc]
    rw [fact]
    exact openOnDomain K _ p B bp cut (fun w => (inside w).2)
  refine ⟨W, m, gen, fun x hx h => all x ⟨hx, h⟩,
    (mulRel_iff_display W m (prj₁ f) (prj₂ f)).mp ruleW, first, ?_, second, ?_⟩
  · have cov := coversComponents p all (firstMultiplicationChart f W m)
      (by unfold p; rw [pullback.lift_fst_assoc, Category.assoc])
    exact fun x hx h => cov x ⟨hx, h⟩
  · have cov := coversComponents p all (secondMultiplicationChart f W m)
      (by unfold p; rw [pullback.lift_fst_assoc, m.property])
    exact fun x hx h => cov x ⟨hx, h⟩

end
end NeronModelInfra
end

section
namespace NeronModelInfra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
open AbelianVarieties.NOSProofs.AssociativityRestriction.PartialMultiplication

universe u

noncomputable section

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- A flat map sends a generic point of the special fibre to another such point. -/
private theorem specialImage {P Q : Scheme.{u}} (q : Q ⟶ Spec (.of R))
    (i : P ⟶ Q) [Flat i] (x : P) (h : IsMaxSp (i ≫ q) x) : IsMaxSp q (i x) := by
  refine ⟨h.1, fun y hy hq => ?_⟩
  obtain ⟨a, ha, rfl⟩ := Flat.generalizingMap i hy
  exact congrArg i (h.2 a ha hq)

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Both embeddings of the common open of the two models give open product charts. -/
private theorem productChart {Z X Y : Scheme.{u}} (z : Z ⟶ Spec (.of R))
    (x : X ⟶ Spec (.of R)) (y : Y ⟶ Spec (.of R)) (i : SchemeHomOver x y)
    [IsOpenImmersion i.val] :
    ∃ d : pullback z x ⟶ pullback z y, IsOpenImmersion d ∧
      d ≫ pullback.fst z y = pullback.fst z x ∧
      d ≫ pullback.snd z y = pullback.snd z x ≫ i.val ∧
      Set.range d = pullback.snd z y ⁻¹' Set.range i.val := by
  let d := pullback.lift (f := z) (g := y) (pullback.fst z x) (pullback.snd z x ≫ i.val)
    (by rw [Category.assoc, i.property, pullback.condition])
  have hd : IsPullback (pullback.snd z x) d i.val (pullback.snd z y) := by
    apply IsPullback.flip
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback z y)
    rw [pullback.lift_fst, i.property]
    exact IsPullback.of_hasPullback z x
  refine ⟨d, MorphismProperty.of_isPullback (P := @IsOpenImmersion) hd inferInstance,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  exact Stacks.Hilbert.DoubledLine.range_fst_of_isPullback hd.flip

private theorem mulAfter {K : Type u} [Field K] {X A B : Scheme.{u}}
    {x : X ⟶ Spec (.of K)} (L : RelativeGroupLaw K x)
    {a : A ⟶ Spec (.of K)} {b : B ⟶ Spec (.of K)}
    (v : SchemeHomOver b a) (u w : SchemeHomOver a x) :
    NeronModelInfra.schemeHomOverComp v (L.mul a u w) =
      L.mul b (NeronModelInfra.schemeHomOverComp v u) (NeronModelInfra.schemeHomOverComp v w) :=
  L.mul_natural _ _ _ v.property _ _

private theorem beforeChart {S A B C F : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {f : F ⟶ S} (w : SchemeHomOver f a)
    {x : SchemeHomOver a b} {i : SchemeHomOver a c} {y : SchemeHomOver c b}
    (h : x.val = i.val ≫ y.val) :
    NeronModelInfra.schemeHomOverComp w x = NeronModelInfra.schemeHomOverComp
      (NeronModelInfra.schemeHomOverComp w i) y := by
  apply Subtype.ext
  simp only [NeronModelInfra.schemeHomOverComp_coe, h, Category.assoc]

private theorem afterChart {S A B C F : Scheme.{u}} {a : A ⟶ S} {b : B ⟶ S}
    {c : C ⟶ S} {f : F ⟶ S} (w : SchemeHomOver b f) [IsIso w.val]
    {x : SchemeHomOver a b} {i : SchemeHomOver a c} {y : SchemeHomOver c b}
    (h : NeronModelInfra.schemeHomOverComp x w =
      NeronModelInfra.schemeHomOverComp i (NeronModelInfra.schemeHomOverComp y w)) :
    x.val = i.val ≫ y.val := by
  apply (cancel_mono w.val).mp
  rw [Category.assoc]
  exact congrArg Subtype.val h

theorem exists_groupLaw_with_translation_extensions
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK) (hcomm : LXK.IsCommutative)
    (M : ModelFamily R K gK) (hfin : Finite M.ι)
    (hM : ∀ i, Smooth (M.str i) ∧ IsSeparated (M.str i) ∧ LocallyOfFiniteType (M.str i) ∧
      QuasiCompact (M.str i))
    (hpts : M.CatchesIndexOnePoints) :
    ∃ (B : Scheme.{u}) (g : B ⟶ Spec (CommRingCat.of R)) (LB : RelativeGroupLaw R g)
      (e : SchemeHomOver (pullback.snd g (specGenericFibreInclusion R K)) gK),
      Smooth g ∧ IsSeparated g ∧ LocallyOfFiniteType g ∧ QuasiCompact g ∧
      IsIso e.val ∧
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
          (x y : SchemeHomOver t (pullback.snd g (specGenericFibreInclusion R K))),
        NeronModelInfra.schemeHomOverComp ((LB.genericFibre K).mul t x y) e =
          LXK.mul t (NeronModelInfra.schemeHomOverComp x e) (NeronModelInfra.schemeHomOverComp y
            e)) ∧
      (∀ (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
        (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K))
          (pullback.snd g (specGenericFibreInclusion R K)))
        (η : ↑(pullback z g)), (pullback.fst z g ≫ z).base η = IsLocalRing.closedPoint R →
        (∀ y : ↑(pullback z g), y ⤳ η → (pullback.fst z g ≫ z).base y = IsLocalRing.closedPoint R →
          y = η) →
        ∃ (U : (pullback z g).Opens) (_ : η ∈ U) (τ : SchemeHomOver (U.ι ≫ pullback.fst z g ≫ z) g),
          (genericFibreRestrict R K g (U.ι ≫ pullback.fst z g ≫ z) τ).val =
            pullback.map (U.ι ≫ pullback.fst z g ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z g ≫ z) (specGenericFibreInclusion R K) U.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              ((LB.genericFibre K).mul (pullback.snd (pullback.fst z g ≫ z)
                (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z g ≫ z) ⟨pullback.fst z g, rfl⟩) uK)
                (genericFibreRestrict R K g (pullback.fst z g ≫ z)
                  ⟨pullback.snd z g, pullback.condition.symm⟩)).val) := by
  obtain ⟨X, f, e, sm, sep, ft, qc, model, iso, left, right⟩ :=
    exists_model_with_translation_charts K LXK hcomm M hfin hM hpts
  obtain ⟨W, m, a, b, product, l, l', r, r'⟩ :=
    exists_partial_multiplication_of_translation_charts K LXK f e (left X f e) (right X f e)
  obtain ⟨D, V, sub, generic, special, large, stable, dense⟩ :=
    exists_opens_forall_dense_preimage_fibre_of_isOpenImmersion_lift_mul
      K LXK f e W m a b product l l' r r'
  obtain ⟨B, g, L, j, E, s, t, u, v, hj, -, covers, hE, hom, compat, -⟩ :=
    exists_groupLaw_of_dense_fibres K LXK f model e W m a b product l l' r r'
      D V sub generic special large stable dense
  refine ⟨B, g, L, E, s, t, u, v, hE, hom, ?_⟩
  intro Z z _ _ k η hs hmax
  -- Lift the point to the common product, and apply the original chart there.
  let i : SchemeHomOver (D.ι ≫ f) f := ⟨D.ι, rfl⟩
  have : IsOpenImmersion i.val := inferInstanceAs (IsOpenImmersion D.ι)
  obtain ⟨p, hp, pz, pg, range⟩ := productChart z _ g j
  obtain ⟨q, hq, qz, qf, -⟩ := productChart z _ f i
  have mem : η ∈ Set.range p := by
    have h : IsMaxSp (pullback.snd z g ≫ g) η := by
      rw [← pullback.condition]
      exact ⟨hs, hmax⟩
    have h' := specialImage g (pullback.snd z g) η h
    rw [range]
    exact covers _ h'.1 h'.2
  obtain ⟨x, rfl⟩ := mem
  have mx : IsMaxSp (pullback.fst z f ≫ z) (q x) := by
    rw [← isMaxSp_comp_iff q, reassoc_of% qz, ← reassoc_of% pz, isMaxSp_comp_iff]
    exact ⟨hs, hmax⟩
  obtain ⟨U, hx, τ, openChart, rule⟩ :=
    left Z z (NeronModelInfra.schemeHomOverComp k E) _ mx.1 mx.2
  have : Flat τ.val := by
    let shear := pullback.lift (f := z) (g := f) (U.ι ≫ pullback.fst z f) τ.val
      ((Category.assoc _ _ _).trans τ.property.symm)
    have : IsOpenImmersion shear := openChart
    have flat : Flat (shear ≫ pullback.snd z f) := inferInstance
    rwa [show shear ≫ pullback.snd z f = τ.val from pullback.lift_snd _ _ _] at flat
  -- Restrict the output to D as well. Flatness ensures the chosen point survives.
  let A := q ⁻¹ᵁ U
  let w := q.resLE U A le_rfl
  have wq : w ≫ U.ι = A.ι ≫ q := Scheme.Hom.resLE_comp_ι _ _
  let C := (w ≫ τ.val) ⁻¹ᵁ D
  have hit : (⟨x, hx⟩ : A) ∈ C := by
    let y : U := ⟨q x, hx⟩
    have my : IsMaxSp (τ.val ≫ f) y := by
      rw [τ.property]
      exact mx.to_opens U hx
    have out := specialImage f τ.val y my
    have we : w ⟨x, hx⟩ = y := by
      apply U.ι.isOpenEmbedding.injective
      exact congrArg (fun a : (A : Scheme.{u}) ⟶ pullback z f => a ⟨x, hx⟩) wq
    change τ.val (w ⟨x, hx⟩) ∈ D
    rw [we]
    exact special _ out.1 out.2
  let d := C.ι ≫ A.ι ≫ p
  let O := d.opensRange
  let h := d.isoOpensRange.inv
  let c := h ≫ C.ι ≫ A.ι
  let n := h ≫ C.ι ≫ w
  let out := h ≫ (w ≫ τ.val).resLE D C le_rfl
  have cp : c ≫ p = O.ι := by
    simpa only [c, h, O, d, Category.assoc] using Scheme.Hom.isoOpensRange_inv_comp d
  have nq : n ≫ U.ι = c ≫ q := by simp only [n, c, Category.assoc, wq]
  have oi : out ≫ D.ι = n ≫ τ.val := by
    simp only [out, n, Category.assoc, Scheme.Hom.resLE_comp_ι]
  let base := O.ι ≫ pullback.fst z g ≫ z
  have nc : n ≫ U.ι ≫ pullback.fst z f = O.ι ≫ pullback.fst z g := by
    rw [reassoc_of% nq, qz, ← cp, Category.assoc c p, pz]
  let N : SchemeHomOver base (U.ι ≫ pullback.fst z f ≫ z) :=
    ⟨n, by change n ≫ _ = O.ι ≫ pullback.fst z g ≫ z; rw [reassoc_of% nc]⟩
  let Y : SchemeHomOver base (D.ι ≫ f) :=
    ⟨out, by rw [reassoc_of% oi, τ.property]; exact N.property⟩
  let X₀ : SchemeHomOver base (D.ι ≫ f) :=
    ⟨c ≫ pullback.snd z (D.ι ≫ f), by
      change _ = O.ι ≫ pullback.fst z g ≫ z
      rw [Category.assoc c, ← pullback.condition, ← pz, Category.assoc p, reassoc_of% cp]⟩
  let I : SchemeHomOver (U.ι ≫ pullback.fst z f ≫ z) (pullback.fst z f ≫ z) := ⟨U.ι, rfl⟩
  let J : SchemeHomOver base (pullback.fst z g ≫ z) := ⟨O.ι, rfl⟩
  refine ⟨O, Scheme.Hom.mem_opensRange.mpr ⟨⟨⟨x, hx⟩, hit⟩, rfl⟩,
    NeronModelInfra.schemeHomOverComp Y j, ?_⟩
  -- Compare both formulae after evaluating on O. The two inputs and output
  -- all factor through the common model, so the same compatibility suffices.
  rw [← genericFibreRestrict_coe_eq_pullbackMap (K := K) _ _ I (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)] at rule
  rw [← genericFibreRestrict_coe_eq_pullbackMap (K := K) _ _ J (Category.comp_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)]
  have nt : NeronModelInfra.schemeHomOverComp N τ = NeronModelInfra.schemeHomOverComp Y i :=
    Subtype.ext oi.symm
  have nz : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp N I)
      (⟨pullback.fst z f, rfl⟩ : SchemeHomOver (pullback.fst z f ≫ z) z) =
      NeronModelInfra.schemeHomOverComp J ⟨pullback.fst z g, rfl⟩ :=
    Subtype.ext ((Category.assoc _ _ _).trans nc)
  have nx : NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp N I)
      (⟨pullback.snd z f, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst z f ≫ z) f) =
      NeronModelInfra.schemeHomOverComp X₀ i :=
    Subtype.ext (by
      change (n ≫ U.ι) ≫ pullback.snd z f = (c ≫ pullback.snd z (D.ι ≫ f)) ≫ i.val
      rw [nq, Category.assoc c q, qf, Category.assoc c])
  have jx : NeronModelInfra.schemeHomOverComp J
      (⟨pullback.snd z g, pullback.condition.symm⟩ : SchemeHomOver (pullback.fst z g ≫ z) g) =
      NeronModelInfra.schemeHomOverComp X₀ j :=
    Subtype.ext (by
      change O.ι ≫ pullback.snd z g = (c ≫ pullback.snd z (D.ι ≫ f)) ≫ j.val
      rw [← cp, Category.assoc c p, pg, Category.assoc c])
  have common := beforeChart (genericFibreRestrict R K _ _ N)
    (i := genericFibreRestrict R K _ _ I) rule
  rw [mulAfter] at common
  simp only [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp] at common
  rw [nt, nx, nz] at common
  simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc] at common
  apply afterChart E (i := genericFibreRestrict R K _ _ J)
  rw [hom, mulAfter]
  simp only [← schemeHomOverComp_assoc, ← genericFibreRestrict_schemeHomOverComp]
  rw [jx]
  simp only [genericFibreRestrict_schemeHomOverComp, schemeHomOverComp_assoc, compat]
  exact common

end
end NeronModelInfra
end
