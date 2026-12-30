/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.WeakPullback
import Nyll.EtaleCohomology.Classical.ConstantConnecting
import Nyll.EtaleCohomology.Classical.EllPowerSequence
import Mathlib.Algebra.FiveLemma

/-!
# Weak Lefschetz from the first coefficient level

In the boundary degree, use surjectivity in the preceding degree together
with the two injections in the current degree. For surjectivity below the
boundary, use injectivity in the following degree. This keeps both parts
of the statement intact under extensions of coefficient groups.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open EtaleCohomology.Classical EtaleFundamentalGroups.Cohomology

namespace EtaleCohomology.Lefschetz

attribute [local instance] constantSheaf_preservesFiniteLimits

variable {X Y : Scheme.{u}} (j : Y ⟶ X)

private theorem restriction_naturality {A B : AddCommGrpCat.{u}} (u : A ⟶ B) (i : ℕ) :
    (Sheaf.H.map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map u) i).comp
      (constantCohomologyPullback j A i) =
    (constantCohomologyPullback j B i).comp
      (Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map u) i) :=
  AddMonoidHom.ext (constantCohomologyPullback_naturality j A B u i)

variable {S : ShortComplex AddCommGrpCat.{u}} (hS : S.ShortExact)

include hS

private theorem injective_restriction_zero
    (h₁ : Function.Injective (constantCohomologyPullback j S.X₁ 0))
    (h₃ : Function.Injective (constantCohomologyPullback j S.X₃ 0)) :
    Function.Injective (constantCohomologyPullback j S.X₂ 0) := by
  let hX := hS.map_of_exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
  let hY := hS.map_of_exact (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u})
  have : Mono ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map S.f) := hY.mono_f
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hx' :
      Sheaf.H.map ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).map S.g) 0 x = 0 := by
    apply h₃
    rw [← constantCohomologyPullback_naturality, hx, map_zero, map_zero]
  obtain ⟨a, rfl⟩ := Sheaf.H.longSequence_exact₂ hX x hx'
  have ha := (constantCohomologyPullback_naturality j S.X₁ S.X₂ S.f 0 a).trans hx
  have hmono : Function.Injective
      (Sheaf.H.map ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u}).map S.f) 0) :=
    Ext.postcomp_mk₀_injective_of_mono _ _
  have hzero := h₁ ((hmono (ha.trans (map_zero _).symm)).trans (map_zero _).symm)
  exact (congrArg _ hzero).trans (map_zero _)

private theorem injective_restriction_succ (i : ℕ)
    (hprev : Function.Surjective (constantCohomologyPullback j S.X₃ i))
    (h₁ : Function.Injective (constantCohomologyPullback j S.X₁ (i + 1)))
    (h₃ : Function.Injective (constantCohomologyPullback j S.X₃ (i + 1))) :
    Function.Injective (constantCohomologyPullback j S.X₂ (i + 1)) := by
  let hX := hS.map_of_exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
  let hY := hS.map_of_exact (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u})
  exact AddMonoidHom.injective_of_surjective_of_injective_of_injective
    _ _ _ _ _ _ _ _ _ _
    (constantCohomologyPullback_boundary j hS i)
    (restriction_naturality j S.f (i + 1)) (restriction_naturality j S.g (i + 1))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁' hX i _ rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' hX (i + 1)))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₁' hY i _ rfl))
    hprev h₁ h₃

private theorem surjective_restriction (i : ℕ)
    (h₁ : Function.Surjective (constantCohomologyPullback j S.X₁ i))
    (h₃ : Function.Surjective (constantCohomologyPullback j S.X₃ i))
    (hnext : Function.Injective (constantCohomologyPullback j S.X₁ (i + 1))) :
    Function.Surjective (constantCohomologyPullback j S.X₂ i) := by
  let hX := hS.map_of_exact (constantSheaf X.smallEtaleTopology AddCommGrpCat.{u})
  let hY := hS.map_of_exact (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u})
  exact AddMonoidHom.surjective_of_surjective_of_surjective_of_injective
    _ _ _ _ _ _ _ _ _ _
    (restriction_naturality j S.f i) (restriction_naturality j S.g i)
    (constantCohomologyPullback_boundary j hS i)
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃' hX i _ rfl))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₂' hY i))
    ((ShortComplex.ab_exact_iff_function_exact _).mp (Sheaf.H.longSequence_exact₃' hY i _ rfl))
    h₁ h₃ hnext

omit hS

/-- A single mod-ℓ weak Lefschetz theorem suffices for all finite levels.
The assertion includes the boundary degree even when the section has dimension zero. -/
theorem weakLefschetz_finiteLevel_of_mod (ℓ : ℕ) [Fact ℓ.Prime] (d : ℕ)
    (hinj : ∀ i, i ≤ d → Function.Injective (finiteLevelCohomologyPullback ℓ j 0 i))
    (hsurj : ∀ i, i < d → Function.Surjective (finiteLevelCohomologyPullback ℓ j 0 i))
    (r : ℕ) :
    (∀ i, i ≤ d → Function.Injective (finiteLevelCohomologyPullback ℓ j r i)) ∧
    (∀ i, i < d → Function.Surjective (finiteLevelCohomologyPullback ℓ j r i)) := by
  induction r with
  | zero => exact ⟨hinj, hsurj⟩
  | succ r ih =>
    obtain ⟨f, w, hs⟩ := ellPowerReduction_shortExact.{u} (Fact.out : ℓ.Prime).pos r
    constructor
    · intro i hi
      cases i with
      | zero => exact injective_restriction_zero j hs (hinj 0 hi) (ih.1 0 hi)
      | succ i =>
        exact injective_restriction_succ j hs i (ih.2 i hi) (hinj (i + 1) hi) (ih.1 (i + 1) hi)
    · intro i hi
      exact surjective_restriction j hs i (hsurj i hi) (ih.2 i hi) (hinj (i + 1) hi)

end EtaleCohomology.Lefschetz
