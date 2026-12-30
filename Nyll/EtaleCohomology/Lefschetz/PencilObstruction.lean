/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.Extreme
public import Nyll.EtaleCohomology.Lefschetz.PencilCut

/-!
# Reduction of every possible failure to a single smooth pencil

A class in degree `n - i` remains in that degree as the ambient dimension
and the power of the ample class drop together. The top and zeroth powers
are isomorphisms. A failure therefore forces degeneracy of the restriction
of the middle pairing on a positive-dimensional member of a pencil.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X : Scheme.{u}} (n i : ℕ) (hi : i ≤ n)
    (p : X ⟶ Spec (.of k)) [IsProper p] [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L)

/-- Any failure of a Lefschetz isomorphism produces a smooth pencil with
degenerate restricted intersection form in exactly the original source
degree. The axis and the open graph are part of the conclusion. -/
theorem exists_degenerate_pencil_of_not_bijective (ha : @IsAmple X L hL.stacksLine)
    (hf : let _ : Smooth p := SmoothOfRelativeDimension.smooth n p
          ¬ Function.Bijective (lefschetzMap (rationalSmoothCycleClass p hℓ hL) n i hi)) :
    ∃ (m : ℕ), n = m + 1 + i ∧
      ∃ (A : Scheme.{u}) (_ : IsIntegral A) (q : A ⟶ Spec (.of k)) (_ : IsProper q)
        (_ : SmoothOfRelativeDimension (m + 2) q)
        (M : A.Modules) (hM : IsInvertible M) (_ : @IsAmple A M hM.stacksLine)
        (Y : Scheme.{u}) (_ : IsIntegral Y) (j : Y ⟶ A) (_ : IsClosedImmersion j)
        (_ : SmoothOfRelativeDimension (m + 1) (j ≫ q))
        (Z : Set A) (F : SmoothPencil q j Z) (V : Y.Opens) (a : V.toScheme ⟶ F.W)
        (t : rationalEllAdicCohomology ℓ Y (2 * (m + 1)) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]),
        IsAffineOpen V ∧ V.ι ≫ F.e = a ≫ F.v ∧ Function.Injective t ∧
        LinearMap.ker (rationalEllAdicCohomologyPullback ℓ V.ι (m + 1)) ≤
          LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (m + 1)) ∧
        ¬ (LinearMap.BilinForm.restrict
          (tracePairing Y ℓ t (a := m + 1) (b := m + 1) (by omega)).flip
          (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j (m + 1)))).Nondegenerate := by
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  rcases Nat.eq_zero_or_pos i with rfl | hi'
  · exact (hf (bijective_lefschetzMap_zero _ n)).elim
  rcases hi.eq_or_lt with rfl | hlt
  · exact (hf (hardLefschetz_top hℓ _ p hL ha)).elim
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 + i := ⟨n - i - 1, by omega⟩
  refine ⟨m, hm, ?_⟩
  by_contra h
  have step (r : ℕ) (hr : 0 < r) :
      ∀ {A : Scheme.{u}} [IsIntegral A] (q : A ⟶ Spec (.of k)) [IsProper q]
        [SmoothOfRelativeDimension (m + 1 + r) q] {M : A.Modules} (hM : IsInvertible M),
        @IsAmple A M hM.stacksLine →
          Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass q ℓ hℓ hM)
            (m + 1 + r) r (by omega)) := by
    induction r with
    | zero => exact (Nat.lt_irrefl _ hr).elim
    | succ r ih =>
      intro A _ q _ _ M hM hA
      rcases Nat.eq_zero_or_pos r with rfl | hr'
      · obtain ⟨Y, hy, j, hj, hs, Z, F, V, a, t, hv, he, ht, hk, hb⟩ :=
          exists_pencil_reduction_of_isAmple hℓ q m hM hA
        apply hb.mpr
        exact _root_.Classical.byContradiction fun hd => h ⟨A, inferInstance, q, inferInstance,
          inferInstance, M, hM, hA, Y, hy, j, hj, hs, Z, F, V, a, t, hv, he, ht, hk, hd⟩
      · exact bijective_lefschetzMap_succ_of_isAmple hℓ (m + 1 + r) r (by omega) hr'
          q hM hA (ih hr')
  subst n
  exact hf (bijective_lefschetzMap_of_integral p hℓ hL _ i hi ha (step i hi'))

end EtaleCohomology.Lefschetz
