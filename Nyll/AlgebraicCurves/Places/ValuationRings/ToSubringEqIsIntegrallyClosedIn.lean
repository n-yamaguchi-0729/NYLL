/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders
import Mathlib.RingTheory.Localization.AsSubring

/-!
# Normal local models of a curve

A prime of height one gives a place by the Stacks DVR theorem. Its residue map
on the original ring already hits the whole residue field via the constants.
Thus every such prime is maximal.
-/

public section

namespace AlgebraicCurves.Places.Proofs
namespace Exists_place_toSubring_eq_of_isIntegrallyClosedIn_of_isNoetherianRing

open AlgebraicCurve IsLocalRing

namespace ALGAux

private theorem positiveHeight {S : Type*} [CommRing S] [IsDomain S]
    {p : Ideal S} (hp : p ≠ ⊥) : 1 ≤ p.height := by
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  exact (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hx₀)).trans
    (Ideal.height_mono ((Ideal.span_singleton_le_iff_mem _).mpr hx))

theorem dimensionLEOne_of_height_maximalIdeal_le_one (S : Type*) [CommRing S] [IsDomain S]
    [IsLocalRing S] (h : (maximalIdeal S).height ≤ 1) : Ring.DimensionLEOne S := by
  constructor
  intro p hp prime
  have incl := IsLocalRing.le_maximalIdeal prime.ne_top
  have eq : p = maximalIdeal S := by
    apply le_antisymm incl
    by_contra hrev
    have strict := lt_of_le_not_ge incl hrev
    have bound : p.height < (1 : ℕ) :=
      (Ideal.height_le_iff (p := maximalIdeal S) (n := 1)).mp
        (by exact_mod_cast h) p prime strict
    exact (not_lt_of_ge (positiveHeight hp)) (by exact_mod_cast bound)
  exact eq.symm ▸ maximalIdeal.isMaximal S

private def valuationOfLocalModel {F : Type*} [Field F] (R : Subring F)
    [ValuationRing R] [IsFractionRing R F] : ValuationSubring F :=
  .ofSubring R fun x => (ValuationRing.isInteger_or_isInteger R x).imp
    (fun ⟨r, e⟩ => e ▸ r.property) (fun ⟨r, e⟩ => e ▸ r.property)

theorem exists_place_of_isDedekindDomain (L F : Type*) [Field L] [Field F] [Algebra L F]
    (R : Subring F) [IsLocalRing R] [IsDedekindDomain R] [IsFractionRing R F]
    (hL : ∀ a : L, algebraMap L F a ∈ R) (hR : R ≠ ⊤) :
    ∃ P : Place L F, P.toValuationSubring.toSubring = R := by
  have : ValuationRing R := inferInstance
  have proper : valuationOfLocalModel R ≠ ⊤ :=
    fun eq => hR (congrArg ValuationSubring.toSubring eq)
  exact ⟨⟨valuationOfLocalModel R, hL, proper, inferInstanceAs (IsPrincipalIdealRing R)⟩, rfl⟩

private theorem maximalAtHeightOne {L F : Type*} [Field L] [IsAlgClosed L] [Field F]
    [Algebra L F] [IsCurveOver L F] (R : Subring F) [IsNoetherianRing R]
    [IsFractionRing R F] [IsIntegrallyClosed R] (hL : ∀ c : L, algebraMap L F c ∈ R)
    (q : Ideal R) [q.IsPrime] (height : q.height = 1)
    (x : R) (hx : x ∈ q) (nz : x ≠ 0) : q.IsMaximal := by
  let D : Subalgebra R F :=
    Localization.subalgebra.ofField F q.primeCompl q.primeCompl_le_nonZeroDivisors
  let : IsLocalization.AtPrime D q := Localization.subalgebra.isLocalization_ofField F _ _
  let : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D q
  let : IsDiscreteValuationRing D :=
    Stacks.RingTheory.HeightOneOrders.isDiscreteValuationRing_of_height_eq_one q height D
  let V : ValuationSubring F := .ofSubring D.toSubring fun t =>
    (ValuationRing.isInteger_or_isInteger D t).imp
      (fun ⟨a, e⟩ => e ▸ a.property) (fun ⟨a, e⟩ => e ▸ a.property)
  have center (r : R) : (r : F) ∈ V.nonunits ↔ r ∈ q :=
    (ValuationSubring.coe_mem_nonunits_iff (A := V) (a := algebraMap R D r)).trans
      (IsLocalization.AtPrime.to_map_mem_maximal_iff D q r)
  have proper : V ≠ ⊤ := by
    intro eq
    rcases V.mem_nonunits_iff_or.mp ((center x).mpr hx) with zero | inv
    · exact nz (Subtype.ext zero)
    · exact inv (eq.symm ▸ ValuationSubring.mem_top _)
  let P : Place L F := ⟨V, fun a => D.algebraMap_mem ⟨_, hL a⟩, proper,
    inferInstanceAs (IsPrincipalIdealRing D)⟩
  let i : R →+* P.toValuationSubring := (algebraMap R F).codRestrict V.toSubring D.algebraMap_mem
  let reduce : R →+* P.ResidueField := (residue P.toValuationSubring).comp i
  have kernel : RingHom.ker reduce = q := by
    apply Ideal.ext
    intro r
    change residue P.toValuationSubring (i r) = 0 ↔ r ∈ q
    rw [residue_eq_zero_iff]
    exact (V.coe_mem_nonunits_iff (a := i r)).symm.trans (center r)
  let := P.constants.toAlgebra
  have : Module.Finite L P.ResidueField := IsCurveOver.finiteResidue P
  have onto : Function.Surjective reduce := by
    intro b
    obtain ⟨a, ha⟩ := P.residueConstants.surjective b
    refine ⟨⟨_, hL a⟩, ?_⟩
    exact (IsScalarTower.algebraMap_apply L P.toValuationSubring P.ResidueField a).symm.trans ha
  exact kernel ▸ RingHom.ker_isMaximal_of_surjective reduce onto

end ALGAux

open ALGAux in
theorem _root_.AlgebraicCurve.exists_place_toSubring_eq_of_isIntegrallyClosedIn_of_isNoetherianRing
    {L F : Type*} [Field L] [IsAlgClosed L] [Field F] [Algebra L F] [IsCurveOver L F]
    (R : Subring F) [IsLocalRing ↥R] [IsNoetherianRing ↥R] [IsFractionRing ↥R F]
    (hn : IsIntegrallyClosedIn ↥R F)
    (hL : ∀ a : L, algebraMap L F a ∈ R) (hR : R ≠ ⊤) :
    ∃ P : Place L F, P.toValuationSubring.toSubring = R := by
  have : IsIntegrallyClosed R := (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mpr hn
  have : Ring.DimensionLEOne R := by
    constructor
    intro p hp prime
    obtain ⟨x, hx, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    obtain ⟨q, minimal, incl⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    have : q.IsPrime := minimal.1.1
    have height : q.height = 1 :=
      le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q minimal)
        ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
          (mem_nonZeroDivisors_of_ne_zero nz)).trans (Ideal.height_mono minimal.1.2))
    have maxq := maximalAtHeightOne R hL q height x
      (minimal.1.2 (Ideal.mem_span_singleton_self x)) nz
    exact (maxq.eq_of_le prime.ne_top incl) ▸ maxq
  have : IsDedekindDomain R :=
    (isDedekindDomain_iff R F).mpr ⟨inferInstance, ‹_›, ‹_›, (isIntegrallyClosed_iff F).mp ‹_›⟩
  exact exists_place_of_isDedekindDomain L F R hL hR

end Exists_place_toSubring_eq_of_isIntegrallyClosedIn_of_isNoetherianRing
end AlgebraicCurves.Places.Proofs
