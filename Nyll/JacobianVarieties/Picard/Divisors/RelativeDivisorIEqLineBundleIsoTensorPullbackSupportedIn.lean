/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.RelativeDivisorIEqLineBundleIsoTensorPullback
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.EffectiveCartierIdeal
import Nyll.SchemeTheory.Divisors.ConnectedComplement

/-!
# Uniqueness of a supported divisor in a relative linear system

On a simultaneous trivializing open, compare each divisor separately
with the generator of the direct image. The complement of a Cartier
divisor on the test fibre is dense, so the coordinate of either section
is a unit even if the fibre is reducible.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.RelPicard

private theorem avoidance {R : Type u} [CommRing R] {C T : Scheme.{u}}
    {c : C ⟶ Spec (.of R)} [IsSeparated c] {t : T ⟶ Spec (.of R)}
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {d : ℕ} (A : RelEffCartierDiv c d t) (ha : A.SupportedIn U)
    (x : T) (existsPoint : ∃ y, pullback.snd c t y = x) :
    ∃ y, pullback.snd c t y = x ∧ y ∉ A.I.support := by
  let s := T.fromSpecResidueField x
  let sq := isPullback_mapOnProdOver c s (g' := t) rfl
  obtain ⟨z, hz⟩ := existsPoint
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := pullback.snd c t)
    (g := s) z (IsLocalRing.closedPoint _) (hz.trans (Scheme.fromSpecResidueField_apply x _).symm)
  have : Nonempty ↥(pullback c (s ≫ t)) := ⟨sq.isoPullback.inv w⟩
  let D : (pullback c (s ≫ t)).EffectiveCartierDivisor :=
    ⟨(A.pullbackAlong s rfl).I, ((A.pullbackAlong s rfl).isInvertible_I_of_supportedIn U
      (ha.pullbackAlong s rfl)).isEffectiveCartier⟩
  obtain ⟨v, hv⟩ := D.dense_supportComplement.nonempty
  refine ⟨mapOnProdOver c s (g' := t) rfl v, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact Scheme.fromSpecResidueField_apply x _
  · change v ∉ (A.I.comap (mapOnProdOver c s rfl)).support at hv
    rw [Scheme.IdealSheafData.support_comap] at hv
    exact hv

theorem relEffCartierDiv_I_eq_of_lineBundle_iso_tensor_pullback_of_supportedIn
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (hpush : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F → ∀ (n : ℕ),
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) →
      Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward (pullback.snd c t)).obj F))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    (hne : ∀ x : T, ∃ y : ↥(pullback c t), (pullback.snd c t).base y = x)
    {d₁ d₂ : ℕ} (D₁ : RelEffCartierDiv c d₁ t) (D₂ : RelEffCartierDiv c d₂ t)
    (hD₁U : D₁.SupportedIn U) (hD₂U : D₂.SupportedIn U)
    (N₁ N₂ : T.Modules) (hN₁ : Scheme.Modules.IsInvertible N₁) (hN₂ : Scheme.Modules.IsInvertible
      N₂)
    (e₁ : D₁.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N₁)
    (e₂ : D₂.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N₂) :
    D₁.I = D₂.I := by
  let q := pullback.snd c t
  have line := (Scheme.Modules.isLocallyFreeOfRank_one_iff_isInvertible _).mp (hpush t M hM 1 hfib)
  exact ideal_eq_of_invertible_direct_image q M hM line D₁.I D₂.I
    (D₁.isInvertible_I_of_supportedIn U hD₁U) (D₂.isInvertible_I_of_supportedIn U hD₂U)
    (fun x => avoidance U D₁ hD₁U x (hne x)) (fun x => avoidance U D₂ hD₂U x (hne x))
    N₁ N₂ hN₁ hN₂ e₁ e₂

end AlgebraicGeometry.RelPicard
