/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.FlatCochainModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.FiniteModules
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.BaseChangeEquiv
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleAlternatingSumFinrankCohomologyBaseChangeEq

/-! # Euler characteristic after base change -/

public section

open CategoryTheory Module
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- Padding by a zero term avoids choosing a predecessor of the cover size. -/
private theorem padded_sum {A : Type u} [Field A] {Y : Scheme.{u}} {ρ : Y ⟶ Spec (.of A)}
    (G : OModulePresheaf ρ) (V : Y.OrderedAffineCover) :
    G.eulerChar V = (Module.finrank A (G.H0 V) : ℤ) +
      ∑ i ∈ Finset.range (Fintype.card V.ι), (-1 : ℤ) ^ (i + 1) *
        (Module.finrank A (G.HSucc V i) : ℤ) := by
  rw [G.eulerChar_eq_sum_range_of_card_le V (Nat.le_succ _), Finset.sum_range_succ']
  simp only [cechFinrank_zero, cechFinrank_succ, pow_zero, one_mul]
  exact add_comm _ _

theorem exists_forall_eulerChar_baseChange_eq_of_locallyTrivial_of_isLocalRing
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R] {X : Scheme.{u}} (π : X ⟶ Spec
      (.of R))
    [IsProper π] [Flat π] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
    (𝒰 : X.OrderedAffineCover) :
    ∃ χ₀ : ℤ, ∀ (A : Type u) [Field A] [Algebra R A],
      (toOModulePresheaf (Limits.pullback.snd π (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst π (Scheme.TwoAffineOpenCover.specMap R A))).obj M)).eulerChar
              (𝒰.baseChange π A)
        = χ₀ := by
  let F := toOModulePresheaf π M
  have : ∀ i, Module.Flat R (F.cochain 𝒰 i) :=
    flat_cochain_ofModules_of_locallyTrivial π M htriv 𝒰
  have finite : F.CechFinite 𝒰 := cechFinite_ofModules_of_locallyTrivial π M htriv 𝒰
  obtain ⟨χ, invariant⟩ :=
    exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing
      R (F.cochain 𝒰) (F.d 𝒰) (F.d_comp_d 𝒰) (Fintype.card 𝒰.ι)
      (fun _ hi => F.subsingleton_cochain_of_card_le 𝒰 hi.le) finite.1 finite.2
  refine ⟨χ, ?_⟩
  intro A _ _
  let s := Scheme.TwoAffineOpenCover.specMap R A
  let G := toOModulePresheaf (Limits.pullback.snd π s)
    ((Scheme.Modules.pullback (Limits.pullback.fst π s)).obj M)
  let V := 𝒰.baseChange π A
  obtain ⟨⟨⟨zero⟩, higher⟩, _⟩ :=
    nonempty_cech_baseChange_equiv_of_locallyTrivial π 𝒰 M htriv A
  choose quotient spec using higher
  rw [padded_sum]
  exact invariant A (G.H0 V) zero (G.HSucc V) quotient
    (fun i => (spec i).1) (fun i => (spec i).2)

end AlgebraicGeometry.OModulePresheaf
