/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Mathlib.RingTheory.Trace.Quotient
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Nyll.AlgebraicCurves.Places.Basic

public import Nyll.AlgebraicCurves.Places.NormTrace.ResidueTrace

/-!
# Strict lower bounds for orders of traces

An integral element of strictly positive order in each branch lies in every
prime of the closed fibre. Its reduction is nilpotent, so its trace vanishes
in the residue field. Scaling by a base element of any prescribed order gives
the shifted bound, including negative shifts.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_trace_eq_zero_or_neg_add_one_le_ord_trace_of_forall_le_ord
open AlgebraicCurve

namespace TraceCeil


open IsDedekindDomain IsLocalRing

section Fibre

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F']
  [IsScalarTower K F F'] [FiniteDimensional F F'] [Algebra.IsSeparable F F']

variable (v : Place K F)

scoped instance instFreeIntegralClosureAt : Module.Free v.toValuationSubring
  (Place.integralClosureAt F' v) :=
  Place.ResidueTrace.Blocks.instFreeIntegralClosureAt (F' := F') v

/-- Use the same closed fibre as in the block trace computation. -/
abbrev conductorIdeal : Ideal (Place.integralClosureAt F' v) :=
  Place.ResidueTrace.Blocks.conductorIdeal v

noncomputable scoped instance conductorQuotientAlgebra :
    Algebra (ResidueField v.toValuationSubring) (Place.integralClosureAt F' v ⧸ conductorIdeal (F'
      := F') v) :=
  Place.ResidueTrace.Blocks.conductorQuotientAlgebra (F' := F') v

scoped instance instIsScalarTowerConductorQuot :
    IsScalarTower v.toValuationSubring (ResidueField v.toValuationSubring)
      (Place.integralClosureAt F' v ⧸ conductorIdeal (F' := F') v) :=
  IsScalarTower.of_algebraMap_eq' rfl

scoped instance instFiniteConductorQuot :
    Module.Finite (ResidueField v.toValuationSubring) (Place.integralClosureAt F' v ⧸
      conductorIdeal (F' := F') v) :=
  Place.ResidueTrace.Blocks.finite_quotient_of_conductorLE v (conductorIdeal (F' := F') v)

scoped instance instIsArtinianConductorQuot : IsArtinianRing (Place.integralClosureAt F' v ⧸
  conductorIdeal (F' := F') v) :=
  IsArtinianRing.of_finite (ResidueField v.toValuationSubring) _

theorem trace_mem_maximalIdeal_of_forall_ord_pos (c : Place.integralClosureAt F' v)
    (hc : ∀ w : Place K F', w.restrict F = v → 0 < w.ord (algebraMap (Place.integralClosureAt F' v)
      F' c)) :
    Algebra.trace v.toValuationSubring (Place.integralClosureAt F' v) c ∈ maximalIdeal
      v.toValuationSubring := by
  let I := conductorIdeal (F' := F') v
  let q := Ideal.Quotient.mk I
  have nil : IsNilpotent (q c) := by
    refine (nilpotent_iff_mem_prime (x := q c)).mpr ?_
    intro p hp
    have incl : I ≤ p.comap q := by
      intro b hb
      change Ideal.Quotient.mk I b ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
      exact p.zero_mem
    have nz : p.comap q ≠ ⊥ := fun eq =>
      Place.ResidueTrace.Blocks.conductorIdeal_ne_bot (F' := F') v
        (bot_unique (incl.trans_eq eq))
    let P : HeightOneSpectrum (Place.integralClosureAt F' v) :=
      ⟨p.comap q, Ideal.comap_isPrime p q, nz⟩
    change c ∈ P.asIdeal
    rcases eq_or_ne c 0 with rfl | nonzero
    · exact P.asIdeal.zero_mem
    have over := Place.restrict_placeOfPrime P
    have inside := (Place.mem_fiberCenter_iff_ord_pos over nonzero).mpr (hc _ over)
    rw [Place.fiberCenter_placeOfPrime] at inside
    exact inside
  rw [← residue_eq_zero_iff, Place.ResidueTrace.Blocks.residue_trace_eq_trace_mk]
  exact (Algebra.isNilpotent_trace_of_isNilpotent
    (R := ResidueField v.toValuationSubring) nil).eq_zero

theorem trace_eq_zero_or_lt_ord_trace (z : F') (_hz0 : z ≠ 0)
    (hz : ∀ w : Place K F', w.restrict F = v → 0 < w.ord z) :
    Algebra.trace F F' z = 0 ∨ 0 < v.ord (Algebra.trace F F' z) := by
  obtain ⟨c, eq⟩ := v.exists_integralClosureAt_of_forall_mem
    (f := z) (fun w hw => w.integral_iff_order.mpr (hz w hw).le)
  have vanish := trace_mem_maximalIdeal_of_forall_ord_pos v c (by rw [eq]; exact hz)
  let r := Algebra.trace v.toValuationSubring (Place.integralClosureAt F' v) c
  have localOrder : (r : F) = 0 ∨ 0 < v.ord (r : F) :=
    (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos r.property).mp vanish
  have commute : (r : F) = Algebra.trace F F' z := by
    rw [← eq, ← Algebra.algebraMap_intTrace (A := v.toValuationSubring) (K := F)
      (L := F') (B := Place.integralClosureAt F' v), Algebra.intTrace_eq_trace] ; rfl
  rw [← commute]
  exact localOrder

/-- A base element of order n translates strict positivity by e times n in each branch. -/
theorem shiftedTrace (n : ℤ) (g : F')
    (bound : ∀ w : Place K F', w.restrict F = v →
      -((w.ramificationIndex F : ℤ) * n) + 1 ≤ w.ord g) :
    Algebra.trace F F' g = 0 ∨ -n + 1 ≤ v.ord (Algebra.trace F F' g) := by
  refine or_iff_not_imp_left.mpr fun nonzero => ?_
  have ng : g ≠ 0 := fun h => nonzero (by rw [h, map_zero])
  obtain ⟨t, ht⟩ := v.exists_ord_eq_one
  have nt : t ≠ 0 := fun h => zero_ne_one (v.ord_zero.symm.trans (h ▸ ht))
  let b := t ^ n
  have nb : b ≠ 0 := zpow_ne_zero _ nt
  have order : v.ord b = n := (v.ord_zpow t n).trans (by rw [ht, mul_one])
  have positive (w : Place K F') (over : w.restrict F = v) : 0 < w.ord (b • g) := by
    rw [Algebra.smul_def, w.ord_mul ((map_ne_zero _).mpr nb) ng, w.ord_restrict, over, order]
    have := bound w over
    omega
  have result := trace_eq_zero_or_lt_ord_trace v (b • g) (smul_ne_zero nb ng) positive
  rw [map_smul, smul_eq_mul, v.ord_mul nb nonzero] at result
  have pos := result.resolve_left (mul_ne_zero nb nonzero)
  rw [order] at pos
  omega

end Fibre

end TraceCeil

open TraceCeil in
theorem _root_.AlgebraicCurve.Place.trace_eq_zero_or_neg_add_one_le_ord_trace_of_forall_le_ord
    {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [IsAlgClosed k]
    [IsCurveOver k F] [IsCurveOver k F']
    (φ : F →ₐ[k] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong k φ) (hsep : SeparableAlong
      k φ)
    (x : Place k F) (S : Finset (Place k F')) (hS : ∀ y : Place k F', y ∈ S ↔ y.restrictAlong φ hφ
      = x)
    (a : ℤ) (g : F') (hg : ∀ y ∈ S, -((Place.ramificationIndexAlong φ y : ℤ) * a) + 1 ≤ y.ord g) :
    let := AlgebraicCurve.algebraAlong φ
    Algebra.trace F F' g = 0 ∨ -a + 1 ≤ x.ord (Algebra.trace F F' g) := by
  intro alongAlgebra
  have := isScalarTower_along φ
  have : FiniteDimensional F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  exact shiftedTrace x a g fun w over => hg w ((hS w).mpr over)

end AlgebraicCurves.Places.Proofs.Place_trace_eq_zero_or_neg_add_one_le_ord_trace_of_forall_le_ord
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
