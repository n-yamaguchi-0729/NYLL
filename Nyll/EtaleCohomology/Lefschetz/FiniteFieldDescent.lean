/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FibreComparison
public import Nyll.EtaleCohomology.Lefschetz.AmpleClass
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Nyll.EtaleCohomology.Families.FibreTransport
import Nyll.SchemeTheory.ProjectiveSpace.AmpleModel
import Nyll.SchemeTheory.ProjectiveSpace.IntegralAmpleModel
import Nyll.SchemeTheory.ProjectiveSpace.FiniteSpecialization

/-!
# Reducing geometric Hard Lefschetz to algebraic closures of finite fields

Spread a high tensor power of the polarization over a finite type
integer subalgebra, then pass to its integral closure in the given
field. This last base is connected and carries compatible coordinates
for all prime-power roots at once. A geometric point over a closed
point of the finite type stage supplies a fibre over the algebraic
closure of a finite field. Smooth proper transport respects cup product
by the global class of the line bundle. The dimension and exponent do
not change during this reduction.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme.Modules
open EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) (hℓ : IsUnit (ℓ : K))

private theorem bijective_lefschetzMap_of_model [IsIntegral X]
    {R F : Type u} [CommRing R] [IsDomain R] [Field F] [IsAlgClosed F]
    {V : Scheme.{u}} [IsIntegral V] (v : V ⟶ Spec (.of R)) [IsProper v]
    (n i : ℕ) (hi : i ≤ n) [SmoothOfRelativeDimension n v]
    (d : EllPowerCoordinates R ℓ) (hR : IsUnit (ℓ : R))
    {M : V.Modules} (hM : IsInvertible M) (ha : @IsAmple V M hM.stacksLine)
    (a : X ⟶ V) (ι : R →+* K) (sq : IsPullback a p v (Spec.map (CommRingCat.ofHom ι)))
    (φ : R →+* F) (hF : IsUnit (ℓ : F))
    (H : ∀ {T : Scheme.{u}} [IsIntegral T] (q : T ⟶ Spec (.of F)) [IsProper q]
      [SmoothOfRelativeDimension n q] {L : T.Modules} (hL : IsInvertible L),
      @IsAmple T L hL.stacksLine →
        Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass q ℓ hF hL) n i hi)) :
    Function.Bijective (lefschetzMap
      (rationalInvertibleModuleCycleClass p ℓ hℓ (hM.pullback a)) n i hi) := by
  let t := Spec.map (CommRingCat.ofHom φ)
  let b := Limits.pullback.fst v t
  let q := Limits.pullback.snd v t
  have hq : IsPullback b q v t := IsPullback.of_hasPullback v t
  have : Smooth v := SmoothOfRelativeDimension.smooth n v
  have : IsProper p := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) sq inferInstance
  have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hq inferInstance
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) hq inferInstance
  have : SmoothOfRelativeDimension n q :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension n) hq inferInstance
  have : IsAffineHom b := MorphismProperty.of_isPullback (P := @IsAffineHom) hq.flip
    (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom φ))))
  let z := modelCycleClass v d hR hM
  obtain ⟨e, he⟩ := Families.exists_rational_fibre_transport v
    (Spec.map (CommRingCat.ofHom ι)) p a sq t q b hq (KummerCoordinates.unit_sections v hR)
  rw [← rationalSmoothCycleClass_eq p hℓ (hM.pullback a)]
  apply (bijective_lefschetzMap_modelCycleClass_iff v d hR hM a p ι sq.w hℓ n i hi).mp
  apply (bijective_lefschetzMap_iff_of_intertwining
    (rationalEllAdicCohomologyPullback ℓ a 2 z) (rationalEllAdicCohomologyPullback ℓ b 2 z)
    e (fun j x => he (i := j) (j := 2) rfl x z) n i hi).mpr
  apply (bijective_lefschetzMap_modelCycleClass_iff v d hR hM b q φ hq.w hF n i hi).mpr
  exact bijective_lefschetzMap_of_integral q hF (hM.pullback b) n i hi
    (hM.isAmple_pullback_of_isAffineHom ha b) H

/-- For integral schemes the Lefschetz assertion over any algebraically
closed field follows from the same assertion over algebraic closures of
finite fields, in precisely the given dimension and exponent. -/
theorem bijective_lefschetzMap_of_algebraicClosure_finite_integral
    [IsIntegral X] [IsProper p] (n i : ℕ) (hi : i ≤ n) [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    (H : ∀ (k : Type u) [Field k] [Finite k] (hk : IsUnit (ℓ : AlgebraicClosure k))
      {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of (AlgebraicClosure k))) [IsProper q]
      [SmoothOfRelativeDimension n q] {M : Y.Modules} (hM : IsInvertible M),
      @IsAmple Y M hM.stacksLine →
        Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass q ℓ hk hM) n i hi)) :
    Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL) n i hi) := by
  obtain ⟨m, hm, h⟩ := exists_ample_model_of_isAmple p n hL ha hℓ
  obtain ⟨T, hT, hTℓ, U, u, b, M, hM, hu, hs, hb, hA, ⟨e⟩⟩ := h m le_rfl
  let S := integralClosure T K
  obtain ⟨V, v, a, N, hN, hV, hv, hsm, sq, hNamp, ⟨e'⟩⟩ :=
    exists_integral_ample_model_of_subalgebra p u n b hb hM hA S
  have : Algebra.FiniteType ℤ T := (Subalgebra.fg_iff_finiteType _).mp hT
  obtain ⟨k, hk, hfin, ⟨φ⟩⟩ := exists_map_to_algebraicClosure_finite T S
  have hS : IsUnit (ℓ : S) := by simpa only [map_natCast] using hTℓ.map (algebraMap T S)
  have hF : IsUnit (ℓ : AlgebraicClosure k) := by simpa only [map_natCast] using hS.map φ
  let d := EllPowerCoordinates.overIntegralClosure T (EllPowerCoordinates.ofField hℓ)
  apply (bijective_lefschetzMap_of_iso_tensorPow_iff hℓ p hL (hN.pullback a)
    hm (e ≪≫ e') n i hi).mp
  apply bijective_lefschetzMap_of_model p hℓ v n i hi d hS hN hNamp a
    (algebraMap S K) sq φ hF
  intro Y _ q _ _ M' hM' hA'
  exact H k hF q hM' hA'

/-- General geometric reduction to integral schemes over algebraic
closures of finite fields. The source may be disconnected or empty. -/
theorem bijective_lefschetzMap_of_algebraicClosure_finite
    [IsProper p] [Smooth p] (n i : ℕ) (hi : i ≤ n) [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine)
    (H : ∀ (k : Type u) [Field k] [Finite k] (hk : IsUnit (ℓ : AlgebraicClosure k))
      {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of (AlgebraicClosure k))) [IsProper q]
      [SmoothOfRelativeDimension n q] {M : Y.Modules} (hM : IsInvertible M),
      @IsAmple Y M hM.stacksLine →
        Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass q ℓ hk hM) n i hi)) :
    Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hℓ hL) n i hi) := by
  apply bijective_lefschetzMap_of_integral p hℓ hL n i hi ha
  intro Y _ q _ _ M hM hA
  exact bijective_lefschetzMap_of_algebraicClosure_finite_integral q hℓ n i hi hM hA H

end EtaleCohomology.Lefschetz
