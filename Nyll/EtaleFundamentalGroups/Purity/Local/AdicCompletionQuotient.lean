/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import StacksFrontier.RingTheory.AdicCompletion.PowSMulCompletion

/-!
# The first quotient of an adic completion

For a finitely generated ideal `I`, reduction of the `I`-adic completion
modulo the extended ideal is canonically the original quotient `R ⧸ I`.
For a Noetherian local ring this identifies the residue rings before and after completion.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe u

open IsLocalRing

/-- Reduction modulo the extended ideal identifies the first quotient of an
adic completion with the original quotient. -/
noncomputable def adicCompletionQuotientEquiv
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) :
    AdicCompletion I R ⧸ I.map (algebraMap R (AdicCompletion I R)) ≃+*
      R ⧸ I :=
  (Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (AdicCompletion.evalOneₐ_surjective I))

@[simp]
theorem adicCompletionQuotientEquiv_mk
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG)
    (x : AdicCompletion I R) :
    adicCompletionQuotientEquiv I hI
        (Ideal.Quotient.mk (I.map (algebraMap R (AdicCompletion I R))) x) =
      AdicCompletion.evalOneₐ I x := by
  rw [adicCompletionQuotientEquiv, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

@[simp]
theorem adicCompletionQuotientEquiv_algebraMap_mk
    {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG) (x : R) :
    adicCompletionQuotientEquiv I hI
        (Ideal.Quotient.mk (I.map (algebraMap R (AdicCompletion I R)))
          (algebraMap R (AdicCompletion I R) x)) =
      Ideal.Quotient.mk I x := by
  rw [adicCompletionQuotientEquiv_mk]
  change AdicCompletion.evalOneₐ I (AdicCompletion.of I R x) =
    Ideal.Quotient.mk I x
  exact AdicCompletion.evalOneₐ_of I x

/-- The residue ring of a Noetherian local ring is unchanged by maximal-adic
completion.  The source ideal is stated as the actual maximal ideal of the
completed local ring. -/
noncomputable def maximalAdicCompletionResidueEquiv
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    AdicCompletion (maximalIdeal R) R ⧸
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ≃+*
      R ⧸ maximalIdeal R :=
  (Ideal.quotEquivOfEq AdicCompletion.maximalIdeal_eq_map).trans
    (adicCompletionQuotientEquiv (maximalIdeal R)
      (maximalIdeal R).fg_of_isNoetherianRing)

@[simp]
theorem maximalAdicCompletionResidueEquiv_mk
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : AdicCompletion (maximalIdeal R) R) :
    maximalAdicCompletionResidueEquiv R
        (Ideal.Quotient.mk
          (maximalIdeal (AdicCompletion (maximalIdeal R) R)) x) =
      AdicCompletion.evalOneₐ (maximalIdeal R) x := by
  rw [maximalAdicCompletionResidueEquiv, RingEquiv.trans_apply,
    Ideal.quotEquivOfEq_mk, adicCompletionQuotientEquiv_mk]

@[simp]
theorem maximalAdicCompletionResidueEquiv_algebraMap_mk
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (x : R) :
    maximalAdicCompletionResidueEquiv R
        (Ideal.Quotient.mk
          (maximalIdeal (AdicCompletion (maximalIdeal R) R))
          (algebraMap R (AdicCompletion (maximalIdeal R) R) x)) =
      Ideal.Quotient.mk (maximalIdeal R) x := by
  rw [maximalAdicCompletionResidueEquiv_mk]
  change AdicCompletion.evalOneₐ (maximalIdeal R)
      (AdicCompletion.of (maximalIdeal R) R x) =
    Ideal.Quotient.mk (maximalIdeal R) x
  exact AdicCompletion.evalOneₐ_of (maximalIdeal R) x

end EtaleFundamentalGroups

end
