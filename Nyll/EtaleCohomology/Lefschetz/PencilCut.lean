/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.Axis
public import Nyll.EtaleCohomology.Lefschetz.AmpleClass
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.SmoothPencil

/-!
# The geometric reduction to a smooth pencil

For any ample line bundle, two sections of the same high power give
a smooth proper pencil over an affine open of the line. On the open of
the marked fibre away from the axis the pencil is a graph. Classes
vanishing on that open already come from the ambient space.

The trace is chosen so that the restricted intersection form detects
the original exponent-one Lefschetz map, even if the chosen power is
divisible by the coefficient prime.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 2) p]

private theorem axis_kernel (j : Y ⟶ X) [IsClosedImmersion j]
    [SmoothOfRelativeDimension (m + 1) (j ≫ p)]
    (U : X.Opens) (ha : IsAffineOpen U) (hu : Set.range U.ι.base = (Set.range j.base)ᶜ)
    {M : X.Modules} (hM : IsInvertible M) (hA : @IsAmple X M hM.stacksLine)
    (D : Y.IdealSheafData) (V : Y.Opens) (hb : IsAffineOpen V)
    (hv : Set.range V.ι.base = (Set.range D.subschemeι.base)ᶜ)
    (hz : rationalEllAdicCohomologyPullback ℓ V.ι 2
      (rationalInvertibleModuleCycleClass (j ≫ p) ℓ hℓ (hM.pullback j)) = 0)
    (hd : Nonempty D.subscheme → topologicalKrullDim D.subscheme = (m : WithBot ℕ∞))
    (hs : 0 < m → IsIntegral D.subscheme ∧
      SmoothOfRelativeDimension m (D.subschemeι ≫ j ≫ p)) :
    LinearMap.ker (rationalEllAdicCohomologyPullback ℓ V.ι (m + 1)) ≤
      LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (m + 1)) := by
  cases m with
  | zero =>
    have he := injective_pullback_of_curve_complement hℓ (j ≫ p) D.subschemeι
      (fun h => by simpa using hd h) V.ι hv
    rw [LinearMap.ker_eq_bot.mpr he]
    exact bot_le
  | succ a =>
    obtain ⟨hi, hs'⟩ := hs (Nat.succ_pos _)
    apply ker_pullback_le_range_of_smooth_axis hℓ p a j U ha hu D.subschemeι
      (rationalInvertibleModuleCycleClass p ℓ hℓ hM) V hb hv
    · rw [rationalInvertibleModuleCycleClass_pullback]
      exact rationalInvertibleModuleCycleClass_ne_zero_of_isAmple hℓ (a + 2) (by omega)
        (j ≫ p) (hM.pullback j) (hM.isAmple_pullback_of_isClosedImmersion hA j)
    · rw [rationalInvertibleModuleCycleClass_pullback]
      exact hz

/-- Geometric data for the only exponent not treated by the outer
induction step. In particular the axis condition is a conclusion for
this pencil, including in ambient dimension two. -/
theorem exists_pencil_reduction_of_isAmple
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (j : Y ⟶ X) (_ : IsClosedImmersion j)
      (_ : SmoothOfRelativeDimension (m + 1) (j ≫ p))
      (Z : Set X) (F : SmoothPencil p j Z) (V : Y.Opens) (a : V.toScheme ⟶ F.W)
      (t : rationalEllAdicCohomology ℓ Y (2 * (m + 1)) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]),
      IsAffineOpen V ∧ V.ι ≫ F.e = a ≫ F.v ∧ Function.Injective t ∧
      LinearMap.ker (rationalEllAdicCohomologyPullback ℓ V.ι (m + 1)) ≤
        LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (m + 1)) ∧
      (Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL)
        (m + 2) 1 (by omega)) ↔
        (LinearMap.BilinForm.restrict
          (tracePairing Y ℓ t (a := m + 1) (b := m + 1) (by omega)).flip
          (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (m + 1)))).Nondegenerate) := by
  obtain ⟨d, hd, h⟩ := exists_smooth_section_and_axis_of_isAmple p (m + 1)
    (Nat.succ_pos _) hL ha
  obtain ⟨M, hM', s, ⟨e⟩, hs, hi, hdim, w, hw, hD, hsm⟩ := h d le_rfl
  have hM : IsInvertible M := (isLocallyFreeOfRank_one_iff_isInvertible _).mp
    (IsLocallyFreeOfRank.of_iso e ((isLocallyFreeOfRank_one_iff_isInvertible _).mpr
      (hL.tensorPow d)))
  let j := (@AlgebraicGeometry.zeroScheme X M hM' s).subschemeι
  let I := @AlgebraicGeometry.zeroScheme X M hM' w
  let D := I.comap j
  have hA := hL.isAmple_of_iso_tensorPow ha hd hM e
  obtain ⟨F⟩ := SmoothPencil.of_sections p (m + 1) M s w hi hdim
  obtain ⟨U, hu, hU, hz⟩ := exists_affineComplement_cycleClass_eq_zero p ℓ hℓ hM hA s hs
  obtain ⟨V, hv, hV, ht⟩ := exists_affineComplement_cycleClass_eq_zero (j ≫ p) ℓ hℓ
    (hM.pullback j) (hM.isAmple_pullback_of_isClosedImmersion hA j) _ hw
  have hV' : Set.range V.ι.base = (Set.range D.subschemeι.base)ᶜ := by
    exact hV.trans (congrArg
      (fun J : (@AlgebraicGeometry.zeroScheme X M hM' s).subscheme.IdealSheafData =>
        (Set.range J.subschemeι.base)ᶜ) (Stacks.Divisors.zeroScheme_pullback j M w))
  have hsub : Set.range V.ι.base ⊆ j.base ⁻¹' (I.support : Set X)ᶜ := by
    rw [hV', Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap]
    exact le_rfl
  obtain ⟨a, he, -⟩ := F.exists_lift_off_axis V.ι hsub
  have hη := rationalInvertibleModuleCycleClass_ne_zero_of_isAmple hℓ (m + 2)
    (by omega) p hM hA
  obtain ⟨t, hit, ht'⟩ := exists_trace_middle_iff_of_smooth_divisor hℓ p (m + 1) j _
    U hU hη hz hu
  refine ⟨_, hi, j, inferInstance, hdim, _, F, V, a, t, hv, he, hit,
    axis_kernel hℓ p m j U hu hU hM hA D V hv hV' ht hD hsm, ?_⟩
  exact (bijective_lefschetzMap_of_iso_tensorPow_iff hℓ p hL hM hd e _ _ _).symm.trans ht'

end EtaleCohomology.Lefschetz
