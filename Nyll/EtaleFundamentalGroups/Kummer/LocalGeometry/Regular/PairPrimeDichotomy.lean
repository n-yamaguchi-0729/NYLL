/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.KrullDimension.Zero
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
import StacksFrontier.RingTheory.AdicCompletion.MapOfPowLe
public import Nyll.EtaleFundamentalGroups.Kummer.LocalGeometry.HeightTwo.MaximalAdicCompletionGeometry
public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain

/-!
# Prime ideals containing one member of a regular pair

In a two-dimensional regular local ring presented by a regular parameter
pair, every prime containing the first parameter is either its principal
height-one prime or the closed point.  This elementary dichotomy is useful
after maximal-adic completion: contraction to the original non-closed
branch rules out the second alternative and hence identifies the completed
branch without a formal-fibre comparison hypothesis.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open IsLocalRing
open RingTheory.Sequence

universe u

/-- The first parameter quotient is regular local of dimension one,
hence a DVR by Stacks 00PD. -/
theorem exists_isDiscreteValuationRing_quotient_of_regularPair
    {T : Type u} [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    {a b : T}
    (hreg : IsRegular T [a, b])
    (hgen : Ideal.ofList [a, b] = maximalIdeal T) :
    ∃ _ : IsDomain (T ⧸ Ideal.span {a}), IsDiscreteValuationRing (T ⧸ Ideal.span {a}) := by
  apply ((isDiscreteValuationRing_tfae (T ⧸ Ideal.span {a})).out 3 1).mp
  have hdim := quotientPrefix_ringKrullDim_eq_length_of_regularSystem [a] [b] hreg hgen
  rw [Ideal.ofList_singleton] at hdim
  exact ⟨(quotient_geometry_of_mem_regularSystem hreg hgen List.mem_cons_self).2,
    by simpa using hdim⟩

/-- Quotienting a completed regular pair by its first parameter produces
a DVR with the other parameter as uniformizer. Reduction of the source
onto its residue field is surjective. Swapping the pair gives the other
branch. -/
theorem completedRegularPair_parameterQuotient
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x y : R} (hreg : IsRegular R [x, y])
    (hgen : Ideal.ofList [x, y] = maximalIdeal R) :
    let S := AdicCompletion (maximalIdeal R) R
    let I := Ideal.span ({algebraMap R S x} : Set S)
    let Q := S ⧸ I
    ∃ _ : IsDomain Q, ∃ _ : IsDiscreteValuationRing Q,
      maximalIdeal Q = Ideal.span {Ideal.Quotient.mk I (algebraMap R S y)} ∧
      Function.Surjective ((Ideal.Quotient.mk (maximalIdeal Q)).comp
        ((Ideal.Quotient.mk I).comp (algebraMap R S))) := by
  intro S I Q
  have : IsNoetherianRing S := AdicCompletion.isNoetherianRing (maximalIdeal R)
  have h := maximalAdicCompletion_regularPair_geometry hreg hgen
  obtain ⟨hdom, hdvr⟩ :=
    exists_isDiscreteValuationRing_quotient_of_regularPair h.2.1 h.2.2.1
  refine ⟨hdom, hdvr, ?_, ?_⟩
  · rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective]
    simpa only [I, List.map_cons, List.map_nil, Ideal.ofList_singleton] using
      (regularSystem_quotientHead h.2.1 h.2.2.1).2.symm
  · intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨r, hr⟩ := AdicCompletion.exists_sub_mem_map_pow (maximalIdeal R)
      (Ideal.fg_of_isNoetherianRing _) 1 b
    rw [pow_one, ← AdicCompletion.maximalIdeal_eq_map] at hr
    refine ⟨r, ?_⟩
    rw [RingHom.comp_apply, RingHom.comp_apply]
    symm
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have : IsLocalHom (Ideal.Quotient.mk I) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    exact map_nonunit (Ideal.Quotient.mk I) _ hr

/-- A prime of the maximal-adic completion which contracts to the first
parameter prime is exactly the extension of that parameter prime.

The quotient by the mapped parameter is a DVR.  Thus a strict enlargement
would be the closed point, which is excluded by contraction to the original
non-closed branch. -/
theorem maximalAdicCompletion_prime_eq_mapped_span_first_of_under_eq
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x y : R}
    (hreg : IsRegular R [x, y])
    (hgen : Ideal.ofList [x, y] = maximalIdeal R)
    (q : Ideal (AdicCompletion (maximalIdeal R) R)) [q.IsPrime]
    (hunder : q.under R = Ideal.span ({x} : Set R)) :
    q = Ideal.span
      ({algebraMap R (AdicCompletion (maximalIdeal R) R) x} :
        Set (AdicCompletion (maximalIdeal R) R)) := by
  classical
  let Rhat := AdicCompletion (maximalIdeal R) R
  let xhat : Rhat := algebraMap R Rhat x
  have hxq : Ideal.span ({xhat} : Set Rhat) ≤ q := by
    apply q.span_singleton_le_iff_mem.mpr
    change x ∈ q.under R
    rw [hunder]
    exact Ideal.mem_span_singleton_self x
  have hxNotMax : Ideal.span ({x} : Set R) ≠ maximalIdeal R := by
    obtain ⟨_, hdvr⟩ := exists_isDiscreteValuationRing_quotient_of_regularPair hreg hgen
    intro hmax
    apply IsDiscreteValuationRing.not_isField (R ⧸ Ideal.span {x})
    apply (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
    rw [hmax]
    infer_instance
  have hqNotMax : q ≠ maximalIdeal Rhat := by
    intro hqmax
    have hqUnderMax : q.under R = maximalIdeal R := by
      rw [hqmax]
      exact IsLocalRing.maximalIdeal_comap (algebraMap R Rhat)
    exact hxNotMax (hunder.symm.trans hqUnderMax)
  let Ihat : Ideal Rhat := Ideal.span ({xhat} : Set Rhat)
  obtain ⟨_, hdvr, _, _⟩ := completedRegularPair_parameterQuotient hreg hgen
  by_cases hqI : q = Ihat
  · simpa only [Ihat, Rhat, xhat] using hqI
  · let qbar : Ideal (Rhat ⧸ Ihat) :=
      q.map (Ideal.Quotient.mk Ihat)
    have hker : RingHom.ker (Ideal.Quotient.mk Ihat) ≤ q := by
      simpa only [Ideal.mk_ker, Ihat] using hxq
    have hqbarPrime : qbar.IsPrime :=
      Ideal.map_isPrime_of_surjective
        Ideal.Quotient.mk_surjective hker
    have hqbarNe : qbar ≠ ⊥ := by
      intro hzero
      have hqLeI : q ≤ Ihat := by
        have hqLeKer : q ≤ RingHom.ker (Ideal.Quotient.mk Ihat) :=
          (Ideal.map_eq_bot_iff_le_ker (Ideal.Quotient.mk Ihat)).mp hzero
        simpa only [Ideal.mk_ker] using hqLeKer
      exact hqI (le_antisymm hqLeI hxq)
    have hqbarMax : qbar.IsMaximal :=
      hqbarPrime.isMaximal hqbarNe
    let : qbar.IsMaximal := hqbarMax
    have hcomapMax :
        (qbar.comap (Ideal.Quotient.mk Ihat)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective
        (Ideal.Quotient.mk Ihat) Ideal.Quotient.mk_surjective
    have hcomap : qbar.comap (Ideal.Quotient.mk Ihat) = q := by
      calc
        qbar.comap (Ideal.Quotient.mk Ihat) =
            q ⊔ RingHom.ker (Ideal.Quotient.mk Ihat) := by
          exact Ideal.comap_map_of_surjective
            (Ideal.Quotient.mk Ihat) Ideal.Quotient.mk_surjective q
        _ = q := sup_eq_left.mpr hker
    have hqMax : q.IsMaximal := by
      simpa only [hcomap] using hcomapMax
    exact (hqNotMax (IsLocalRing.eq_maximalIdeal hqMax)).elim

end EtaleFundamentalGroups.Kummer

end
