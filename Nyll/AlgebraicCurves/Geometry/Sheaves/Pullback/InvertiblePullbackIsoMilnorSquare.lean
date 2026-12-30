/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Choose
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.InvertibleModuleFrameCriterion
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackUnitComposition

import Nyll.SchemeTheory.Modules.Sections.FibreProductSectionsBijective
import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
import Nyll.SchemeTheory.Modules.Frames.FrameBridge
import Nyll.AlgebraicCurves.Geometry.Sheaves.Invertible.InvertibleRationalFrames
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit

/-!
# Gluing line bundles on a Milnor square

Evaluate the fibre product of the two direct images on opens. Frames on the
two closed pieces differ over the intersection by a unit, which lifts locally
along the composite closed immersion to the ambient scheme. After rescaling,
the scalar Milnor condition gives coordinates in the fibre product. The two
adjoint projections agree on the overlap by the pullback square formula.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_unit_smul)

namespace AlgebraicGeometry.Scheme.Modules

open LocalTrivialization

section

variable {W Y : Scheme.{u}}

private theorem liftAmbientUnit (i : Y ⟶ W) [IsClosedImmersion i] {U : W.Opens}
    (aff : IsAffineOpen U) {w : W} (hw : w ∈ U) (u : (Γ(Y, i ⁻¹ᵁ U) : Type u)ˣ) :
    ∃ (V : W.Opens) (h : V ≤ U), w ∈ V ∧
      ∃ a : Γ(W, V), IsUnit a ∧ i.app V a = rO (i.preimage_mono h) u.val := by
  by_cases inside : w ∈ Set.range i.base
  · obtain ⟨x, rfl⟩ := inside
    obtain ⟨a, ha⟩ := i.app_surjective U aff u.val
    have pre : i ⁻¹ᵁ W.basicOpen a = i ⁻¹ᵁ U := by
      rw [Scheme.preimage_basicOpen, ha, Y.basicOpen_of_isUnit u.isUnit]
    have hx : x ∈ i ⁻¹ᵁ W.basicOpen a := pre.ge hw
    refine ⟨_, W.basicOpen_le a, hx, rO (W.basicOpen_le a) a,
      RingedSpace.isUnit_res_basicOpen _ a, ?_⟩
    rw [← ha]
    exact ConcreteCategory.congr_hom (i.naturality (homOfLE (W.basicOpen_le a)).op) a
  let C : W.Opens := ⟨(Set.range i.base)ᶜ,
    (IsClosedImmersion.isClosedEmbedding i).isClosed_range.isOpen_compl⟩
  have empty : i ⁻¹ᵁ (U ⊓ C) = ⊥ := bot_unique fun y hy => (hy.2 ⟨y, rfl⟩).elim
  have hsub := CommRingCat.subsingleton_of_isTerminal (Y.sheaf.isTerminalOfEqEmpty empty)
  exact ⟨U ⊓ C, inf_le_left, ⟨hw, inside⟩, 1, isUnit_one, @Subsingleton.elim _ hsub _ _⟩

private theorem frameAbove (i : Y ⟶ W) [IsFinite i] {L : Y.Modules} (line : IsInvertible L)
    (w : W) : ∃ U : W.Opens, w ∈ U ∧ ∀ V ≤ U,
      ∃ s : Γ(L, i ⁻¹ᵁ V), IsFrameOn s (i ⁻¹ᵁ V) := by
  obtain ⟨U, mem, ⟨iso⟩⟩ := line.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite i w
  obtain ⟨s, frame⟩ := exists_isFrameOn_of_pullback_iso_unit _ iso
  exact ⟨U, mem, fun V h => ⟨_, (frame.map (homOfLE (i.preimage_mono h))).mono
    (i.preimage_mono h)⟩⟩

private theorem projectedIso (i : Y ⟶ W) {M : W.Modules} {L : Y.Modules}
    (p : M ⟶ (pushforward i).obj L) (U : W → W.Opens) (cover : iSup U = ⊤)
    (s : ∀ w, Γ(M, U w)) (basis : ∀ w, IsFrameOn (s w) (U w))
    (images : ∀ w, IsFrameOn (M := L) (p.app (U w) (s w)) (i ⁻¹ᵁ U w)) :
    IsIso (((pullbackPushforwardAdjunction i).homEquiv M L).symm p) :=
  isIso_of_isFrameOn_of_iSup_eq_top _ (fun w => i ⁻¹ᵁ U w)
    (by rw [← Scheme.Hom.preimage_iSup, cover, Scheme.Hom.preimage_top])
    (fun w => pullbackLocalSection i (s w)) (fun w => p.app _ (s w))
    (fun w => (basis w).pullbackLocalSection i) images
    (fun w => homEquiv_symm_app_pullbackLocalSection i p (s w))

end

section

variable {W V₁ V₂ Z : Scheme.{u}} {i₁ : V₁ ⟶ W} {i₂ : V₂ ⟶ W}
  {j₁ : Z ⟶ V₁} {j₂ : Z ⟶ V₂} (sq : j₁ ≫ i₁ = j₂ ≫ i₂)
  {L₁ : V₁.Modules} {L₂ : V₂.Modules}
  (φ : (Modules.pullback j₁).obj L₁ ≅ (Modules.pullback j₂).obj L₂)

include sq in
private theorem overlap (U : W.Opens) : j₂ ⁻¹ᵁ (i₂ ⁻¹ᵁ U) = j₁ ⁻¹ᵁ (i₁ ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq]

private noncomputable def fromLeft : (pushforward i₁).obj L₁ ⟶
    (pushforward (j₂ ≫ i₂)).obj ((Modules.pullback j₂).obj L₂) :=
  (pushforward i₁).map ((pullbackPushforwardAdjunction j₁).unit.app L₁ ≫
    (pushforward j₁).map φ.hom) ≫ (pushforwardComp j₁ i₁).hom.app _ ≫
    (pushforwardCongr sq).hom.app _

private noncomputable def fromRight (i : V₂ ⟶ W) (j : Z ⟶ V₂) (N : V₂.Modules) :
    (pushforward i).obj N ⟶ (pushforward (j ≫ i)).obj ((Modules.pullback j).obj N) :=
  (pushforward i).map ((pullbackPushforwardAdjunction j).unit.app N) ≫
    (pushforwardComp j i).hom.app _

private theorem leftValue (U : W.Opens) (s : Γ(L₁, i₁ ⁻¹ᵁ U)) :
    (fromLeft sq φ).app U s = rM _ (overlap sq U).le
      (φ.hom.app _ (pullbackLocalSection j₁ s)) := by
  simp only [fromLeft, Hom.comp_app, pushforward_map_app]
  rfl

private theorem rightValue (U : W.Opens) (s : Γ(L₂, i₂ ⁻¹ᵁ U)) :
    (fromRight i₂ j₂ L₂).app U s = pullbackLocalSection j₂ s := rfl

private theorem matchingFrames [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    [IsClosedImmersion j₂] (h₁ : IsInvertible L₁) (h₂ : IsInvertible L₂) (w : W) :
    ∃ (V : W.Opens) (s : Γ(L₁, i₁ ⁻¹ᵁ V)) (t : Γ(L₂, i₂ ⁻¹ᵁ V)), w ∈ V ∧
      IsFrameOn s (i₁ ⁻¹ᵁ V) ∧ IsFrameOn t (i₂ ⁻¹ᵁ V) ∧
        (fromLeft sq φ).app V s = (fromRight i₂ j₂ L₂).app V t := by
  obtain ⟨U₁, hw₁, first⟩ := frameAbove i₁ h₁ w
  obtain ⟨U₂, hw₂, second⟩ := frameAbove i₂ h₂ w
  obtain ⟨U, aff, hw, le⟩ := exists_isAffineOpen_mem_and_subset
    (X := W) (x := w) (U := U₁ ⊓ U₂) ⟨hw₁, hw₂⟩
  obtain ⟨x, hx⟩ := first U (le.trans inf_le_left)
  obtain ⟨y, hy⟩ := second U (le.trans inf_le_right)
  let k := j₂ ≫ i₂
  let T := (Modules.pullback j₂).obj L₂
  let A := fromLeft sq φ
  let B := fromRight i₂ j₂ L₂
  have fx : IsFrameOn (M := T) (A.app U x) (k ⁻¹ᵁ U) := by
    rw [show A = fromLeft sq φ from rfl, leftValue]
    exact ((((hx.pullbackLocalSection j₁).map_iso φ).map
      (homOfLE (overlap sq U).le)).mono (overlap sq U).le)
  have fy : IsFrameOn (M := T) (B.app U y) (k ⁻¹ᵁ U) := hy.pullbackLocalSection j₂
  obtain ⟨u, ratio⟩ := frameSection_unit_smul fy fx
  obtain ⟨V, sub, mem, a, unit, val⟩ := liftAmbientUnit k aff hw u
  let s := rM L₁ (i₁.preimage_mono sub) x
  let t := rM L₂ (i₂.preimage_mono sub) y
  have hs : IsFrameOn s (i₁ ⁻¹ᵁ V) :=
    (hx.map (homOfLE (i₁.preimage_mono sub))).mono (i₁.preimage_mono sub)
  have ht : IsFrameOn t (i₂ ⁻¹ᵁ V) :=
    (hy.map (homOfLE (i₂.preimage_mono sub))).mono (i₂.preimage_mono sub)
  refine ⟨V, s, i₂.app V a • t, mem, hs, isFrameOn_unit_smul ht _ (unit.map (i₂.app V).hom), ?_⟩
  have eq := congrArg (rM T (k.preimage_mono sub)) ratio
  erw [rM_smul, ← val] at eq
  have ax : A.app V s = rM T (k.preimage_mono sub) (A.app U x) :=
    PresheafOfModules.naturality_apply A.val (homOfLE sub).op x
  have by' : B.app V t = rM T (k.preimage_mono sub) (B.app U y) :=
    PresheafOfModules.naturality_apply B.val (homOfLE sub).op y
  change A.app V s = B.app V (a • (show Γ((pushforward i₂).obj L₂, V) from t))
  rw [Hom.app_smul, ax, by']
  exact eq.symm

variable {L : W.Modules}
  (p : L ⟶ (pushforward i₁).obj L₁) (q : L ⟶ (pushforward i₂).obj L₂)

private theorem componentBasis {Y : Scheme.{u}} {i : Y ⟶ W} {M : Y.Modules}
    (π : L ⟶ (pushforward i).obj M) {U V : W.Opens} (h : V ≤ U) {s : Γ(L, U)}
    (hs : IsFrameOn (M := M) (π.app U s) (i ⁻¹ᵁ U)) :
    IsFrameOn (M := M) (π.app V (rM L h s)) (i ⁻¹ᵁ V) := by
  have nat : π.app V (rM L h s) = rM M (i.preimage_mono h) (π.app U s) :=
    PresheafOfModules.naturality_apply π.val (homOfLE h).op s
  rw [nat]
  exact (hs.map _).mono (i.preimage_mono h)

private theorem componentScale {Y : Scheme.{u}} {i : Y ⟶ W} {M : Y.Modules}
    (π : L ⟶ (pushforward i).obj M) {U : W.Opens} (s : Γ(L, U)) (a : Γ(W, U)) :
    π.app U (a • s) = i.app U a • (show Γ(M, i ⁻¹ᵁ U) from π.app U s) :=
  Hom.app_smul π a s

private theorem compatibleSections (comm : p ≫ fromLeft sq φ = q ≫ fromRight i₂ j₂ L₂)
    (U : W.Opens) (t : Γ(L, U)) :
    rM _ (overlap sq U).le (φ.hom.app _ (pullbackLocalSection j₁ (p.app U t))) =
      pullbackLocalSection j₂ (q.app U t) := by
  have eq := congrArg (fun f => f.app U t) comm
  rw [Hom.comp_app, Hom.comp_app, CategoryTheory.comp_apply, CategoryTheory.comp_apply] at eq
  exact (leftValue sq φ U _).symm.trans (eq.trans (rightValue U _))

private theorem descentCoordinates (U : W.Opens)
    (injection : Function.Injective (fun a : Γ(W, U) => (i₁.app U a, i₂.app U a)))
    (patch : ∀ (a : Γ(V₁, i₁ ⁻¹ᵁ U)) (b : Γ(V₂, i₂ ⁻¹ᵁ U)),
      rO (overlap sq U).le (j₁.app _ a) = j₂.app _ b →
      ∃ c : Γ(W, U), i₁.app U c = a ∧ i₂.app U c = b)
    (sep : Function.Injective (fun z : Γ(L, U) => (p.app U z, q.app U z)))
    (comm : p ≫ fromLeft sq φ = q ≫ fromRight i₂ j₂ L₂)
    (s : Γ(L, U))
    (hp : IsFrameOn (M := L₁) (p.app U s) (i₁ ⁻¹ᵁ U))
    (hq : IsFrameOn (M := L₂) (q.app U s) (i₂ ⁻¹ᵁ U)) :
    Function.Bijective fun a : Γ(W, U) => a • s := by
  have pairs := compatibleSections sq φ p q comm U
  constructor
  · intro a b e
    apply injection
    apply Prod.ext
    · apply (frameSection_bijective hp).1
      exact (componentScale p s a).symm.trans
        ((congrArg (p.app U) e).trans (componentScale p s b))
    · apply (frameSection_bijective hq).1
      exact (componentScale q s a).symm.trans
        ((congrArg (q.app U) e).trans (componentScale q s b))
  · intro t
    obtain ⟨a, ha⟩ := (frameSection_bijective hp).2 (p.app U t)
    obtain ⟨b, hb⟩ := (frameSection_bijective hq).2 (q.app U t)
    have compat : rO (overlap sq U).le (j₁.app _ a) = j₂.app _ b := by
      apply (frameSection_bijective (hq.pullbackLocalSection j₂)).1
      have e := pairs t
      dsimp only at ha hb
      erw [← ha, ← hb, pullbackLocalSection_smul, Hom.app_smul, rM_smul,
        pairs s, pullbackLocalSection_smul] at e
      exact e
    obtain ⟨c, ca, cb⟩ := patch a b compat
    refine ⟨c, sep (Prod.ext ?_ ?_)⟩
    · exact (componentScale p s c).trans (ca.symm ▸ ha)
    · exact (componentScale q s c).trans (cb.symm ▸ hb)

private theorem squareSection (U : W.Opens) (s : Γ(L, U)) :
    (Stacks.Cech.pullbackSquareIso i₂ i₁ j₂ j₁ sq L).hom.app _
      (rM _ (overlap sq U).le (pullbackLocalSection j₁ (pullbackLocalSection i₁ s))) =
        pullbackLocalSection j₂ (pullbackLocalSection i₂ s) := by
  have e := Stacks.Cech.pullbackSquareIso_pullbackSections i₂ i₁ j₂ j₁ sq L
    (V := U) (V₀ := i₁ ⁻¹ᵁ U) (V' := i₂ ⁻¹ᵁ U) (T := j₂ ⁻¹ᵁ (i₂ ⁻¹ᵁ U))
    le_rfl (overlap sq U).le le_rfl le_rfl s
  simp only [Stacks.Cech.restr_self] at e
  exact e

private theorem projectionsAgree (comm : p ≫ fromLeft sq φ = q ≫ fromRight i₂ j₂ L₂) :
    (Modules.pullback j₁).map (((pullbackPushforwardAdjunction i₁).homEquiv L L₁).symm p) ≫
      φ.hom = (Stacks.Cech.pullbackSquareIso i₂ i₁ j₂ j₁ sq L).hom ≫
        (Modules.pullback j₂).map (((pullbackPushforwardAdjunction i₂).homEquiv L L₂).symm q) := by
  apply ((pullbackPushforwardAdjunction j₁).homEquiv _ _).injective
  apply pullback_hom_ext i₁
  intro U s
  rw [← app_pullbackLocalSection, ← app_pullbackLocalSection]
  let h := (overlap sq U).le
  have square := squareSection sq U s
  apply (sectionsAtEqualOpens ((Modules.pullback j₂).obj L₂) (overlap sq U).symm).injective
  have natural {S T : Z.Modules} (a : S ⟶ T) (v : Γ(S, j₁ ⁻¹ᵁ (i₁ ⁻¹ᵁ U))) :
      rM T h (a.app _ v) = a.app _ (rM S h v) :=
    (PresheafOfModules.naturality_apply a.val (homOfLE h).op v).symm
  change rM ((Modules.pullback j₂).obj L₂) h _ = rM ((Modules.pullback j₂).obj L₂) h _
  rw [Hom.comp_app, CategoryTheory.comp_apply, ← pullbackLocalSection_app,
    homEquiv_symm_app_pullbackLocalSection, natural
      ((Stacks.Cech.pullbackSquareIso i₂ i₁ j₂ j₁ sq L).hom ≫ _), Hom.comp_app,
    CategoryTheory.comp_apply, square, ← pullbackLocalSection_app,
    homEquiv_symm_app_pullbackLocalSection]
  exact compatibleSections sq φ p q comm U s

end

theorem exists_isInvertible_pullback_iso_of_milnorSquare
    {W V₁ V₂ Z : Scheme.{u}} (i₁ : V₁ ⟶ W) (i₂ : V₂ ⟶ W) (j₁ : Z ⟶ V₁) (j₂ : Z ⟶ V₂)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion j₂] (hsq : j₁ ≫ i₁ = j₂ ≫ i₂)
    (hmil : ∀ U : W.Opens,
      Function.Injective (fun f : Γ(W, U) => ((i₁.app U) f, (i₂.app U) f)) ∧
        ∀ (g₁ : Γ(V₁, i₁ ⁻¹ᵁ U)) (g₂ : Γ(V₂, i₂ ⁻¹ᵁ U)),
          Z.presheaf.map
              (eqToHom (show j₂ ⁻¹ᵁ (i₂ ⁻¹ᵁ U) = j₁ ⁻¹ᵁ (i₁ ⁻¹ᵁ U) by
                rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, hsq])).op
            ((j₁.app (i₁ ⁻¹ᵁ U)) g₁) = (j₂.app (i₂ ⁻¹ᵁ U)) g₂ →
          ∃ f : Γ(W, U), (i₁.app U) f = g₁ ∧ (i₂.app U) f = g₂)
    (L₁ : V₁.Modules) (hL₁ : Scheme.Modules.IsInvertible L₁)
    (L₂ : V₂.Modules) (hL₂ : Scheme.Modules.IsInvertible L₂)
    (φ : (Scheme.Modules.pullback j₁).obj L₁ ≅ (Scheme.Modules.pullback j₂).obj L₂) :
    ∃ (L : W.Modules), Scheme.Modules.IsInvertible L ∧
      ∃ (α₁ : (Scheme.Modules.pullback i₁).obj L ≅ L₁) (α₂ : (Scheme.Modules.pullback i₂).obj L ≅
        L₂),
        (Scheme.Modules.pullback j₁).map α₁.hom ≫ φ.hom =
          ((Scheme.Modules.pullbackComp j₁ i₁).app L).hom ≫ ((Scheme.Modules.pullbackCongr hsq).app
            L).hom ≫
            ((Scheme.Modules.pullbackComp j₂ i₂).app L).inv ≫ (Scheme.Modules.pullback j₂).map
              α₂.hom := by
  obtain ⟨L, p, q, comm, sep, join⟩ :=
    exists_fibreProduct_sections_bijective (fromLeft hsq φ) (fromRight i₂ j₂ L₂)
  have localBasis (w : W) : ∃ (U : W.Opens) (s : Γ(L, U)), w ∈ U ∧
      IsFrameOn (M := L₁) (p.app U s) (i₁ ⁻¹ᵁ U) ∧
      IsFrameOn (M := L₂) (q.app U s) (i₂ ⁻¹ᵁ U) := by
    obtain ⟨U, x, y, mem, hx, hy, same⟩ := matchingFrames hsq φ hL₁ hL₂ w
    obtain ⟨s, e, d⟩ := join U x y same
    exact ⟨U, s, mem, e.symm ▸ hx, d.symm ▸ hy⟩
  choose U s mem hp hq using localBasis
  have cover : iSup U = ⊤ := top_unique fun w _ => Opens.mem_iSup.mpr ⟨w, mem w⟩
  have basis (w : W) : IsFrameOn (s w) (U w) := fun V sub _ =>
    descentCoordinates hsq φ p q V (hmil V).1 (hmil V).2 (sep V) comm _
      (componentBasis p sub (hp w)) (componentBasis q sub (hq w))
  have first := projectedIso i₁ p U cover s basis hp
  have second := projectedIso i₂ q U cover s basis hq
  refine ⟨L, isInvertible_of_frameCover U cover s basis,
    asIso (((pullbackPushforwardAdjunction i₁).homEquiv L L₁).symm p),
    asIso (((pullbackPushforwardAdjunction i₂).homEquiv L L₂).symm q), ?_⟩
  simpa only [asIso_hom, Stacks.Cech.pullbackSquareIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
    using projectionsAgree hsq φ p q comm

end AlgebraicGeometry.Scheme.Modules
