/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness
import StacksFrontier.RingTheory.AdicCompletion.CompletionMap
import StacksFrontier.RingTheory.AdicCompletion.MapOfPowLe

/-!
# Finite-generator presentations of adic completions

Complete polynomial evaluation at the ideal of the variables. The
induced map is surjective because its reduction already contains the
image of every constant. For two generators this also gives a presentation
by iterated power series.
-/

@[expose] public section

noncomputable section

open IsLocalRing MvPolynomial

namespace EtaleFundamentalGroups.Kummer

universe u v

/-- A finite generating family of an ideal gives a presentation of its
completion by multivariate power series, as in Stacks 0316. -/
theorem mvPowerSeries_surjective_adicCompletion_of_generators
    {B : Type u} [CommRing B] {ι : Type v} [Finite ι]
    (t : ι → B) {I : Ideal B} (hgen : Ideal.span (Set.range t) = I) :
    ∃ f : MvPowerSeries ι B →+* AdicCompletion I B, Function.Surjective f := by
  let P := MvPolynomial ι B
  let J : Ideal P := idealOfVars ι B
  let E := AdicCompletion J P
  let T := AdicCompletion I B
  have hJ : J.FG := fg_idealOfVars ι B
  have hmap : J.map (eval t) = I := by
    rw [show J = Ideal.span (Set.range X) from rfl, Ideal.map_span, ← Set.range_comp]
    rw [show (eval t) ∘ X = t from funext (fun i => eval_X i)]
    exact hgen
  have hI : I.FG := by
    rw [← hmap]
    exact hJ.map (eval t)
  let F : E →+* T := adicCompletionMap (eval t) J I hmap.le
  have hF := adicCompletionMap_comp_algebraMap (eval t) J I hmap.le
  let K := J.map (algebraMap P E)
  have hK : K.map F = I.map (algebraMap B T) := by
    change (J.map (algebraMap P E)).map F = _
    rw [Ideal.map_map, hF, ← Ideal.map_map, hmap]
  have : IsPrecomplete K E := (AdicCompletion.isAdicComplete_self J hJ).toIsPrecomplete
  have : IsHausdorff (K.map F) T := by
    rw [hK]
    exact (AdicCompletion.isAdicComplete_self I hI).toIsHausdorff
  have hsurj : Function.Surjective F := by
    refine surjective_of_mk_map_comp_surjective (I := K) F ?_
    rw [hK]
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, hb⟩ := AdicCompletion.exists_sub_mem_map_pow I hI 1 x
    rw [pow_one] at hb
    refine ⟨algebraMap P E (C b), ?_⟩
    have hC : F (algebraMap P E (C b)) = algebraMap B T b := by
      simpa only [RingHom.comp_apply, eval_C] using DFunLike.congr_fun hF (C b)
    rw [RingHom.comp_apply, hC]
    exact (Ideal.Quotient.eq.mpr hb).symm
  let e := MvPowerSeries.toAdicCompletionAlgEquiv ι B
  exact ⟨F.comp e.toRingEquiv.toRingHom, hsurj.comp e.surjective⟩

/-- Two generators of a maximal ideal suffice for a presentation by two
successive ordinary power-series rings. -/
theorem iteratedPowerSeries_surjective_maximalAdicCompletion_of_generators
    {B : Type u} [CommRing B] [IsLocalRing B]
    (t : Fin 2 → B) (hgen : Ideal.span (Set.range t) = maximalIdeal B) :
    ∃ f : PowerSeries (PowerSeries B) →+* AdicCompletion (maximalIdeal B) B,
      Function.Surjective f := by
  obtain ⟨f, hf⟩ := mvPowerSeries_surjective_adicCompletion_of_generators t hgen
  let e : PowerSeries B ≃ₐ[B] MvPowerSeries (Fin 1) B :=
    MvPowerSeries.renameEquiv B (Equiv.ofUnique Unit (Fin 1))
  let g := PowerSeries.map e.toRingEquiv.toRingHom
  have hg : Function.Surjective g := PowerSeries.map_surjective _ e.surjective
  let h := (MvPowerSeries.finSuccEquiv (R := B) (n := 1)).symm
  exact ⟨(f.comp h.toRingEquiv.toRingHom).comp g, (hf.comp h.surjective).comp hg⟩

end EtaleFundamentalGroups.Kummer

end
