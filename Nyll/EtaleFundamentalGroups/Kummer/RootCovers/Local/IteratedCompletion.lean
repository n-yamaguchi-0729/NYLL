/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Finiteness.Ideal
import StacksFrontier.RingTheory.CompleteLocalRing.Noetherian.FGMaximalIdeal
import StacksFrontier.RingTheory.CompleteLocalRing.FiniteEtaleResidueExtension
import StacksFrontier.RingTheory.Henselian.Criteria
public import Nyll.EtaleFundamentalGroups.FiniteEtale.HenselianAscent
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.Residue
public import Nyll.SchemeTheory.FiniteEtale.Henselian.ChosenFactor.Core
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.HenselianFinite

/-!
# Complete local iterated root covers

Completeness and finite generation of the maximal ideal make the base
Noetherian. A finite local algebra over that base is complete for its own
maximal ideal, so the criterion applies to every local iterated root cover.

All algebraic and local structures are installed only inside the proofs.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

universe u

open ValuationTheory.DiscreteValuationField
open Polynomial

/-- Finite generation of the closed point is preserved by a positive
iterated root cover.

At each stage the new maximal ideal is the image of the preceding maximal
ideal together with the single adjoined root.  This explicit producer avoids
installing a Noetherian-ring instance merely to compare the two adic
filtrations. -/
theorem maximalIdeal_fg_iteratedRadical
    {A : Type u} [CommRing A] [IsLocalRing A]
    (hmax : (IsLocalRing.maximalIdeal A).FG)
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    let B := iteratedRadical A r n a
    letI : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
    (IsLocalRing.maximalIdeal B).FG := by
  induction r with
  | zero =>
      change (IsLocalRing.maximalIdeal A).FG
      exact hmax
  | succ r ih =>
      let T : CommAlgCat.{u} A :=
        iteratedRadical A r (Fin.init n) (Fin.init a)
      let f : T[X] :=
        X ^ n (Fin.last r) - C (algebraMap A T (a (Fin.last r)))
      let : IsLocalRing T :=
        isLocalRing_iteratedRadical
          (Fin.init n) (Fin.init a)
          (fun i ↦ hn i.castSucc) (fun i ↦ ha i.castSucc)
      have hmaxT : (IsLocalRing.maximalIdeal T).FG :=
        ih (Fin.init n) (Fin.init a)
          (fun i ↦ hn i.castSucc) (fun i ↦ ha i.castSucc)
      let : Module.FaithfullyFlat A T :=
        faithfullyFlat_iteratedRadical
          (Fin.init n) (Fin.init a) (fun i ↦ hn i.castSucc)
      have haLast :
          algebraMap A T (a (Fin.last r)) ∈ IsLocalRing.maximalIdeal T :=
        map_nonunit (algebraMap A T) _ (ha (Fin.last r))
      let : IsLocalRing (AdjoinRoot f) :=
        isLocalRing_adjoinRoot_X_pow_sub_C (hn (Fin.last r)) haLast
      change (IsLocalRing.maximalIdeal (AdjoinRoot f)).FG
      rw [maximalIdeal_adjoinRoot_X_pow_sub_C
        (hn (Fin.last r)) haLast]
      exact Submodule.FG.sup
        (hmaxT.map (AdjoinRoot.of f))
        (Submodule.fg_span (Set.finite_singleton (AdjoinRoot.root f)))

/-- Completeness ascends to a finite local algebra when the maximal ideal
of the complete base is finitely generated. -/
theorem isAdicComplete_maximalIdeal_of_finite_local_of_fg
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [Module.Finite A B]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hmax : (IsLocalRing.maximalIdeal A).FG) :
    IsAdicComplete (IsLocalRing.maximalIdeal B) B := by
  have hA : IsNoetherianCompleteLocalRing A :=
    ⟨complete_local_ring_noetherian A inferInstance hmax, inferInstance, inferInstance⟩
  exact (IsNoetherianCompleteLocalRing.of_finite_of_isLocalRing (S := B) hA).isComplete

/-- A conditional iterated root cover over a complete local base is
Henselian.  Exponent-one stages may have arbitrary radicands; every
nontrivial stage must still be supported at the closed point. -/
theorem
    henselianLocalRing_iteratedRadical_of_isAdicComplete_of_fg_of_mem_or_eq_one
    {A : Type u} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hmax : (IsLocalRing.maximalIdeal A).FG)
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (hstage : ∀ i,
      a i ∈ IsLocalRing.maximalIdeal A ∨ n i = 1) :
    let B := iteratedRadical A r n a
    let : IsLocalRing B :=
      isLocalRing_iteratedRadical_of_mem_or_eq_one n a hn hstage
    HenselianLocalRing B := by
  dsimp only
  let B := iteratedRadical A r n a
  let : IsLocalRing B :=
    isLocalRing_iteratedRadical_of_mem_or_eq_one n a hn hstage
  let : Module.Finite A B := finite_iteratedRadical n a hn
  let : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
    isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := A) (B := B) hmax
  exact henselianLocalRing_of_isAdicComplete_maximalIdeal B

/-- The unique finite étale chosen factor over an iterated root cover of a
complete local ring with finitely generated maximal ideal is trivial when
the base residue field is separably closed. -/
theorem algebraMap_bijective_of_unique_prime_over_iteratedRadical_of_fg
    {A : Type u} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [IsSepClosed (IsLocalRing.ResidueField A)]
    (hmax : (IsLocalRing.maximalIdeal A).FG)
    {r : ℕ} (n : Fin r → ℕ) (a : Fin r → A)
    (hn : ∀ i, 0 < n i)
    (ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A) :
    let B := iteratedRadical A r n a
    letI : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
    ∀ {S : Type u} [CommRing S] [Algebra B S]
      [Module.Finite B S] [Algebra.Etale B S],
      ∀ (q : Ideal S) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        (∀ Q : Ideal S, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal B) → Q = q) →
        Function.Bijective (algebraMap B S) := by
  dsimp only
  intro S _ _ _ _ q _ _ hunique
  let B := iteratedRadical A r n a
  let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
  let : HenselianLocalRing B :=
    henselianLocalRing_iteratedRadical_of_isAdicComplete_of_fg_of_mem_or_eq_one
      hmax n a hn (fun i ↦ Or.inl (ha i))
  let : Module.FaithfullyFlat A B :=
    faithfullyFlat_iteratedRadical n a hn
  let : IsSepClosed (IsLocalRing.ResidueField B) :=
    isSepClosed_residueField_iteratedRadical n a hn ha
  exact
    algebraMap_bijective_of_unique_prime_over_maximal_of_strictHenselian
      q hunique

end EtaleFundamentalGroups.Kummer

end
