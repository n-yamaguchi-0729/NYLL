/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.TwoAffineEulerCharacteristicConstancy
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineFibreCechRank
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivH1SectionsOf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq

/-! # Clopen loci of constant fibre Euler characteristic -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.RelPicard

theorem exists_fibre_eulerChar_eq_and_isClopen_setOf_fibre_eulerChar_eq
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M) :
    (∀ x : T, ∃ e : ℤ, ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = x →
        ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          (Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 : ℤ) -
            Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 = e) ∧
    ∀ e : ℤ, IsClopen {x : T | ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
      s.base (IsLocalRing.closedPoint k) = x →
        ∀ 𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover,
          (Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 : ℤ) -
            Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 = e} := by
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  let level (n : ℤ) : Set T := {x | ∀ (K : Type u) [Field K] (s : Spec (.of K) ⟶ T),
    s (IsLocalRing.closedPoint K) = x → ∀ W, fibreEulerOn c t M s W = n}
  have uniform (x : T) : ∃ (U : Set T) (d : ℤ), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ n, y ∈ level n ↔ d = n := by
    obtain ⟨U, d, op, hx, value⟩ := localFibreEuler c t 𝒱 hM x
    refine ⟨U, d, op, hx, ?_⟩
    intro y hy n
    constructor
    · intro hn
      have eq := Scheme.fromSpecResidueField_apply y (IsLocalRing.closedPoint (T.residueField y))
      obtain ⟨⟨W⟩, test⟩ := value _ (T.fromSpecResidueField y) (eq.symm ▸ hy)
      exact (test W).symm.trans (hn _ (T.fromSpecResidueField y) eq W)
    · rintro rfl K _ s hs
      exact (value K s (hs.symm ▸ hy)).2
  constructor
  · intro x
    obtain ⟨_, d, _, hx, compare⟩ := uniform x
    exact ⟨d, (compare x hx d).mpr rfl⟩
  · intro n
    change IsClopen (level n)
    have stable (x : T) : ∃ U : Set T, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, y ∈ level n ↔ x ∈ level n := by
      obtain ⟨U, _, op, hx, compare⟩ := uniform x
      exact ⟨U, op, hx, fun y hy => (compare y hy n).trans (compare x hx n).symm⟩
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨U, op, mem, test⟩ := stable x
      exact ⟨U, fun y hy h => hx ((test y hy).mp h), op, mem⟩
    · apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨U, op, mem, test⟩ := stable x
      exact ⟨U, fun y hy => (test y hy).mpr hx, op, mem⟩

end AlgebraicGeometry.RelPicard
