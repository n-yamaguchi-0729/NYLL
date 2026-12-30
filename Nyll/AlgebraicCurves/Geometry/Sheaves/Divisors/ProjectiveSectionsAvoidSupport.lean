/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic

public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.SchemeTheory.Modules.Sections.FiniteSectionsLocallyTrivial
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationCharts
public import Nyll.SchemeTheory.Modules.Frames.FrameFromTrivialization
public import Nyll.SchemeTheory.Modules.Tensor.TensorFrames
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertiblePullbackSectionEqZeroIffMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.InvertibleTensorPow
public import Nyll.SchemeTheory.Modules.Frames.PullbackFrame

import Nyll.SchemeTheory.ProjectiveSpace.TwistingSheafDenominators
import Nyll.SchemeTheory.Modules.Sections.NativeSectionObjects
import Nyll.SchemeTheory.Modules.Quasicoherent.QuasicoherentAffineLocalization
import Nyll.SchemeTheory.Modules.Tensor.TensorSectionNaturality
import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationIso
import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
import Nyll.SchemeTheory.Modules.Sections.SectionsGluing

/-!
# Global frames near a point after twisting

Apply the coordinate numerator theorem to the affine direct image. Its overlap
equation cancels the coordinate change in the tensor power. Once the resulting
global section frames near a point, multiplication by the same coordinate
preserves that neighborhood in every higher degree.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_pullbackLocalSection.PicTanH (isFrameOn_of_map)
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_unit_smul)
open Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal.ZeroSchemeBC (pullbackSection_app)

namespace AlgebraicGeometry.Scheme.Modules.ProjPresentation

open ProjSpace LocalTrivialization

attribute [local instance] MvPolynomial.gradedAlgebra

section

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (.of R)}
  {H L : X.Modules} {N : ℕ} (P : H.ProjPresentation f N) [IsAffineHom P.toProj]

private theorem tensor_scaling {B : X.Opens} (a : Γ(X, B)) (d : ℕ)
    (s : Γ(L, B)) (v : Γ(H, B)) :
    tensorSections (a ^ d • s) (tensorPowSection v d) =
      tensorSections s (tensorPowSection (a • v) d) := by
  rw [tensorPowSection_smul, tensorSections_smul_left, tensorSections_smul_right]

private theorem extendChartFrame [L.IsQuasicoherent] (i : Fin (N + 1))
    {W : X.Opens} (hW : W ≤ P.chartOpen i) (s : Γ(L, P.chartOpen i)) (hs : IsFrameOn s W) :
    ∃ d : ℕ, ∀ n ≥ d, ∃ v : Γ(L ⊗ H.tensorPow n, ⊤), IsFrameOn v W := by
  let F := (Modules.pushforward P.toProj).obj L
  have : F.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom P.toProj L
  obtain ⟨d, t, start, overlaps⟩ := exists_compatible_coordinate_numerators R N F i s
  have initial : t i = s := by
    apply (sectionsAtEqualOpens F (inf_idem (standardOpen R N i)).symm).injective
    have h := start i
    rw [coordinateRatioSection_self, map_one, one_pow, one_smul] at h
    exact h
  let v (j : Fin (N + 1)) : Γ(L ⊗ H.tensorPow d, P.chartOpen j) :=
    tensorSections (L := L) (t j) (rM _ le_top (tensorPowSection (P.σ j) d))
  have agree (j k : Fin (N + 1)) :
      rM _ (inf_le_left : P.chartOpen j ⊓ P.chartOpen k ≤ _) (v j) =
        rM _ inf_le_right (v k) := by
    let A := standardOpen R N j ⊓ standardOpen R N k
    let h : A ≤ standardOpen R N j := inf_le_left
    let B := P.toProj ⁻¹ᵁ A
    let b : B ≤ P.chartOpen j := P.toProj.preimage_mono h
    let c : B ≤ P.chartOpen k := P.toProj.preimage_mono
      (show A ≤ standardOpen R N k from inf_le_right)
    let r := coordinateRatioSection R N j k
    let a := (P.toProj.app A).hom (rO h r)
    have twist : a • rM H (le_top : B ≤ ⊤) (P.σ j) = rM H le_top (P.σ k) := by
      have nat : a = rO b ((P.toProj.app _).hom r) :=
        congrArg (fun ψ => ψ.hom r) (P.toProj.naturality (homOfLE h).op)
      have e := congrArg (rM H b) (P.app_ratio_smul j k)
      rw [rM_smul, rM_rM, rM_rM] at e
      rw [nat]
      exact e
    have num : rM L b (t j) = (P.toProj.app A).hom ((rO h r) ^ d) • rM L c (t k) :=
      overlaps j k
    rw [map_pow] at num
    change (L ⊗ H.tensorPow d).presheaf.map (homOfLE b).op
      (tensorSections (L := L) (t j) (rM _ le_top (tensorPowSection (P.σ j) d))) =
      (L ⊗ H.tensorPow d).presheaf.map (homOfLE c).op
        (tensorSections (L := L) (t k) (rM _ le_top (tensorPowSection (P.σ k) d)))
    erw [map_tensorSections, map_tensorSections]
    change tensorSections (rM L b (t j)) (rM (H.tensorPow d) b
        (rM _ le_top (tensorPowSection (P.σ j) d))) =
      tensorSections (rM L c (t k)) (rM (H.tensorPow d) c
        (rM _ le_top (tensorPowSection (P.σ k) d)))
    have pow (l : Fin (N + 1)) :
        rM (H.tensorPow d) (le_top : B ≤ ⊤) (tensorPowSection (P.σ l) d) =
          tensorPowSection (rM H (le_top : B ≤ ⊤) (P.σ l)) d := by
      unfold rM
      erw [map_tensorPowSection]
    rw [rM_rM, rM_rM, num, pow j, pow k, ← twist]
    exact tensor_scaling a d _ _
  let cover (j : ULift.{u} (Fin (N + 1))) := P.chartOpen j.down
  have full : ⊤ ≤ iSup cover := P.chartOpen_cover.ge.trans
    (iSup_le fun j => le_iSup cover (ULift.up j))
  obtain ⟨w, hw⟩ := (eq_of_forall_map_homOfLE_eq_and_exists_of_compatible
    (L ⊗ H.tensorPow d) cover ⊤ (fun _ => le_top) full).2
      (fun j => v j.down) (fun j k => agree j.down k.down)
  refine ⟨d, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨w, isFrameOn_of_map le_top hW ?_⟩
    have eq : rM _ (le_top : P.chartOpen i ≤ ⊤) w = v i := hw (ULift.up i)
    change IsFrameOn (rM _ (le_top : P.chartOpen i ≤ ⊤) w) W
    rw [eq]
    unfold v
    rw [initial]
    exact hs.tensorSections ((((P.framing i).tensorPowSection d).map (homOfLE le_top)).mono hW)
  | succ n _ ih =>
    obtain ⟨w', hw'⟩ := ih
    rw [tensorPow_succ]
    exact ⟨_, (hw'.tensorSections ((P.framing i).mono hW)).map_iso (α_ L (H.tensorPow n) H)⟩

include P in
private theorem neighborhoodFrames (hL : IsInvertible L) (x : X) :
    ∃ (W : X.Opens) (d : ℕ), x ∈ W ∧
      ∀ n ≥ d, ∃ v : Γ(L ⊗ H.tensorPow n, ⊤), IsFrameOn v W := by
  have : L.IsQuasicoherent := L.isQuasicoherent_of_locallyTrivial hL.exists_trivialization
  obtain ⟨i, hx⟩ := Opens.mem_iSup.mp (P.chartOpen_cover.ge (show x ∈ (⊤ : X.Opens) from trivial))
  obtain ⟨V, e, hxV, he⟩ := hL.exists_isFrameOn x
  have aff : IsAffineOpen (P.chartOpen i) := isAffineOpen_pullbackChart P.toProj i
  obtain ⟨r, hV, hr⟩ := aff.exists_basicOpen_le ⟨x, hxV⟩ hx
  obtain ⟨m, s, eq⟩ := (basicOpenLocalization_of_isQuasicoherent L ⟨_, aff⟩ r).1 (rM L hV e)
  have frame : IsFrameOn s (X.basicOpen r) := by
    apply isFrameOn_of_map (X.basicOpen_le r) le_rfl
    rw [eq, map_pow]
    exact isFrameOn_unit_smul ((he.map (homOfLE hV)).mono hV) _
      ((RingedSpace.isUnit_res_basicOpen X.toRingedSpace r).pow m)
  obtain ⟨d, all⟩ := extendChartFrame P i (X.basicOpen_le r) s frame
  exact ⟨_, d, hr, all⟩

private theorem avoidAtFrame {W : X.Opens} {x : X} (hx : x ∈ W)
    (line : IsInvertible L) {t : Γ(L, ⊤)} (ht : IsFrameOn t W) :
    ∃ s : 𝟙_ X.Modules ⟶ L, x ∉ (zeroSchemeIdeal s).support := by
  obtain ⟨s, hs⟩ := (unitHomEquivTop L).symm.surjective t
  change sectionAt s ⊤ = t at hs
  refine ⟨s, fun bad => ?_⟩
  let K := IsLocalRing.ResidueField (X.presheaf.stalk x)
  let p : Spec (.of K) ⟶ X := X.fromSpecResidueField x
  have point (y : Spec (.of K)) : p y = x := X.fromSpecResidueField_apply x y
  have zero := (line.pullback_zero_iff_image_in_support s p).2
    (fun y => (point y).symm ▸ bad)
  have e := pullbackSection_app p s ⊤
  rw [zero, hs] at e
  have h : IsFrameOn (0 : Γ((Modules.pullback p).obj L, p ⁻¹ᵁ ⊤)) (p ⁻¹ᵁ W) := by
    have hh := ht.pullbackLocalSection p
    rw [← e] at hh
    exact hh
  have full : ⊤ ≤ p ⁻¹ᵁ W := fun y _ => show p y ∈ W from (point y).symm ▸ hx
  have : Nontrivial Γ(Spec (.of K), ⊤) :=
    (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact zero_ne_one ((h.bijective (by rw [Scheme.Hom.preimage_top]) full).1
    (a₁ := 0) (a₂ := 1) (by simp only [map_zero, smul_zero]))

end

theorem exists_forall_le_forall_exists_notMem_support_zeroSchemeIdeal_tensor_tensorPow
    {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    {H : X.Modules} {N : ℕ} (𝔓 : H.ProjPresentation f N) [IsAffineHom 𝔓.toProj]
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ x : X,
      ∃ s : 𝟙_ X.Modules ⟶ L ⊗ H.tensorPow n, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  classical
  have hH : IsInvertible H := by
    refine ⟨fun x => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
      (𝔓.chartOpen_cover.ge (show x ∈ (⊤ : X.Opens) from trivial))
    exact ⟨_, hi, (𝔓.framing i).nonempty_pullback_iso_unit (𝔓.chartOpen i) le_top le_rfl⟩
  have compact : IsCompact (Set.univ : Set X) := by
    have eq : (Set.univ : Set X) = ⋃ i, (𝔓.chartOpen i : Set X) := by
      ext x
      exact iff_of_true (Set.mem_univ x) (Set.mem_iUnion.mpr (Opens.mem_iSup.mp
        (𝔓.chartOpen_cover.ge (show x ∈ (⊤ : X.Opens) from trivial))))
    rw [eq]
    exact isCompact_iUnion fun i => (isAffineOpen_pullbackChart 𝔓.toProj i).isCompact
  choose W d hx frames using neighborhoodFrames 𝔓 hL
  obtain ⟨S, cover⟩ := compact.elim_finite_subcover
    (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨S.sup d, fun n hn x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (cover (Set.mem_univ x))
  obtain ⟨_, ht⟩ := frames y n ((Finset.le_sup (f := d) hy).trans hn)
  exact avoidAtFrame hxy (hL.tensor_tensorPow hH n) ht

end AlgebraicGeometry.Scheme.Modules.ProjPresentation
