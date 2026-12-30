/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.OuterDegrees
import Nyll.EtaleCohomology.Lefschetz.FixedCoinvariants

/-!
# The Lefschetz operator along a smooth divisor

The outer degrees reduce to those of the divisor. For the exponent one,
the adjoint to restriction identifies the obstruction with the radical
of the intersection pairing on the image of restriction. We give two
criteria in terms of the monodromy representation on the divisor.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Representation
open EtaleCohomology.Classical EtaleCohomology.Duality

namespace EtaleCohomology.Lefschetz

-- Test the radical on an arbitrary representation, before specializing
-- to the cohomology of the divisor and its restriction map.
private theorem nondegenerate_restrict_iff_disjoint
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (B : LinearMap.BilinForm K V) [B.IsPerfPair]
    (hB : ∀ σ x y, B (ρ σ x) (ρ σ y) = B x y)
    (S : Submodule K V) (hS : S = ρ.invariants) :
    (B.restrict S).Nondegenerate ↔ Disjoint S (Coinvariants.ker ρ) := by
  subst S
  refine ⟨fun h => Submodule.disjoint_def.mpr ?_, nondegenerate_restrict_of_coinvariants ρ B hB⟩
  intro x hx hk
  have hz : (⟨x, hx⟩ : ρ.invariants) = 0 :=
    h.1 _ (fun y => (mem_coinvariants_ker_iff ρ B hB x).mp hk y.val y.property)
  exact congrArg Subtype.val hz

private theorem nondegenerate_restrict_of_eq
    {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) [ρ.IsSemisimpleRepresentation] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (hinv : ∀ σ x y, B (ρ σ x) (ρ σ y) = B x y)
    (S : Submodule K V) (hS : S = ρ.invariants) : (B.restrict S).Nondegenerate := by
  subst S
  exact nondegenerate_restrict_invariants ρ B hB hinv

-- In the middle degree the trace, the perfect pairing on the ambient
-- variety and its adjoint are all chosen at once.
private theorem trace_criterion
    {K U V W T : Type*} [Field K] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module K U] [Module K V] [Module K W] [FiniteDimensional K U]
    (r : U →ₗ[K] V) (L : U →ₗ[K] W) (B : T → LinearMap.BilinForm K V)
    (good : T → Prop) {Q : Prop} (hQ : Q ↔ Function.Bijective L) (hr : Function.Injective r)
    (hg : ∃ (v : T) (P : W →ₗ[K] U →ₗ[K] K) (g : V →ₗ[K] W),
      good v ∧ P.IsPerfPair ∧ (∀ y x, P (g y) x = B v y (r x)) ∧ ∀ x, g (r x) = L x) :
    ∃ v, good v ∧ (Q ↔ ((B v).restrict (LinearMap.range r)).Nondegenerate) := by
  obtain ⟨v, P, g, hv, hP, hadj, hcomp⟩ := hg
  have he : g.comp r = L := LinearMap.ext hcomp
  refine ⟨v, hv, hQ.trans ?_⟩
  rw [← he]
  exact bijective_gysin_comp_restriction_iff r g P (B v) hr hadj

variable {k : Type u} [Field k] [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : k)) {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (m : ℕ) [SmoothOfRelativeDimension (m + 1) p]
    (j : Y ⟶ X) [IsClosedImmersion j] [SmoothOfRelativeDimension m (j ≫ p)]
    (η : rationalEllAdicCohomology ℓ X 2)
    (U : X.Opens) (hu : Set.range U.ι.base = (Set.range j.base)ᶜ)
    (hη : η ≠ 0) (hs : rationalEllAdicCohomologyPullback ℓ U.ι 2 η = 0)

include hℓ p hu hη hs

variable (ha : IsAffineOpen U)

include ha

/-- A trace on the divisor for which the exponent-one assertion is
equivalent to nondegeneracy on the image of restriction. -/
theorem exists_trace_middle_iff_of_smooth_divisor :
    ∃ v : rationalEllAdicCohomology ℓ Y (2 * m) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Function.Injective v ∧
      (Function.Bijective (lefschetzMap η (m + 1) 1 (by omega)) ↔
        (LinearMap.BilinForm.restrict
          (tracePairing Y ℓ v (a := m) (b := m) (by omega)).flip
          (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))).Nondegenerate) := by
  have hm : m + m = 2 * m := (two_mul m).symm
  have := finiteDimensional_rationalEllAdicCohomology_of_smooth_proper hℓ p (m + 1) m
  have hw (r : ℕ) : Function.Injective (finiteLevelCohomologyPullback ℓ j r m) :=
    (weakLefschetz_finiteLevel_of_affineComplement hℓ p m j U ha hu r).1 m le_rfl
  exact trace_criterion (rationalEllAdicCohomologyPullback ℓ j m) (cupPower η m 1)
    (fun v => (tracePairing Y ℓ v hm).flip) (fun v => Function.Injective v)
    (bijective_lefschetzMap_iff η (m + 1) 1 (by omega))
    (injective_rationalEllAdicCohomologyPullback_of_finiteLevel ℓ j m hw)
    (exists_gysin_of_smooth_divisor hℓ p m j η U hu hη hs m m hm)

/-- The exponent-one assertion uses just the geometric fixed-space
description, invariance of the cup product and semisimplicity.
Duality, the trace normalization and weak Lefschetz are supplied here. -/
theorem bijective_lefschetzMap_one_of_smooth_divisor
    {G : Type*} [Group G] (ρ : Representation ℚ_[ℓ] G (rationalEllAdicCohomology ℓ Y m))
    [ρ.IsSemisimpleRepresentation]
    (hinv : ∀ σ x y, rationalEllAdicCup Y ℓ m m (2 * m) (by omega) (ρ σ x) (ρ σ y) =
      rationalEllAdicCup Y ℓ m m (2 * m) (by omega) x y)
    (hcycles : LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants) :
    Function.Bijective (lefschetzMap η (m + 1) 1 (by omega)) := by
  obtain ⟨v, hv, he⟩ := exists_trace_middle_iff_of_smooth_divisor hℓ p m j η U hu hη hs ha
  have hm : m + m = 2 * m := (two_mul m).symm
  exact he.mpr (nondegenerate_restrict_of_eq ρ (tracePairing Y ℓ v hm).flip
    (isPerfPair_tracePairing_of_smooth_proper hℓ (j ≫ p) m v hv hm).flip.nondegenerate
    (fun σ x y => congrArg v (hinv σ y x)) _ hcycles)

/-- In the presence of invariant cycles, one can test exponent one by
passing just the ambient classes to geometric coinvariants. -/
theorem bijective_lefschetzMap_one_iff_coinvariants
    {G : Type*} [Group G] (ρ : Representation ℚ_[ℓ] G (rationalEllAdicCohomology ℓ Y m))
    (hinv : ∀ σ x y, rationalEllAdicCup Y ℓ m m (2 * m) (by omega) (ρ σ x) (ρ σ y) =
      rationalEllAdicCup Y ℓ m m (2 * m) (by omega) x y)
    (hcycles : LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m) = ρ.invariants) :
    Function.Bijective (lefschetzMap η (m + 1) 1 (by omega)) ↔
      Disjoint (LinearMap.range (rationalEllAdicCohomologyPullback ℓ j m))
        (Coinvariants.ker ρ) := by
  obtain ⟨v, hv, he⟩ := exists_trace_middle_iff_of_smooth_divisor hℓ p m j η U hu hη hs ha
  have hm : m + m = 2 * m := (two_mul m).symm
  let B := (tracePairing Y ℓ v hm).flip
  have : B.IsPerfPair := (isPerfPair_tracePairing_of_smooth_proper hℓ (j ≫ p) m v hv hm).flip
  exact he.trans (nondegenerate_restrict_iff_disjoint ρ B
    (fun σ x y => congrArg v (hinv σ y x)) _ hcycles)

end EtaleCohomology.Lefschetz
