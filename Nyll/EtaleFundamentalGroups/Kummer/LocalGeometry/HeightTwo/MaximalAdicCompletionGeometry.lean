/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Regular.Flat
import StacksFrontier.RingTheory.AdicCompletion.Algebraization
public import Nyll.EtaleFundamentalGroups.Completions.StandardDVF.CompletionAdic
public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain

/-!
# Height-two regular geometry after maximal-adic completion

Faithful flatness carries a regular pair to the completion. Its images
generate the maximal ideal there. Noetherianity of the completion (Stacks
0316) lets us apply the regular-system criteria for domainhood and primality.

For general prime ideals with DVR quotient, the comparison between completion
and quotients also proves primality of the extended ideal.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EtaleFundamentalGroups.Kummer

open IsLocalRing
open RingTheory.Sequence

universe u

/-- If a prime quotient of a Noetherian local ring is a DVR, extension of
that prime to the maximal-adic completion remains prime.

Completion commutes with quotients. The resulting completion of the DVR is
a domain via the standard valued-field model. -/
theorem maximalAdicCompletion_mappedIdeal_isPrime_of_quotientDVR
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (I : Ideal B) [I.IsPrime]
    [IsDiscreteValuationRing (B ⧸ I)] :
    (I.map (algebraMap B
      (AdicCompletion (maximalIdeal B) B))).IsPrime := by
  let Bhat := AdicCompletion (maximalIdeal B) B
  let S := B ⧸ I
  let mB := maximalIdeal B
  let mS := mB.map (algebraMap B S)
  let : IsLocalRing S :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  let : IsNoetherianRing S :=
    isNoetherianRing_of_surjective B S (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  have hmS : mS = maximalIdeal S := by
    exact IsLocalRing.map_maximalIdeal_of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let K := FractionRing S
  have hDVRCompletion :
      IsDomain (AdicCompletion (maximalIdeal S) S) := by
    let Vhat := (standardDVFCompletionCompleteDVF S K).valuationSubring
    let : Algebra S Vhat :=
      standardDVFCompletionValuationSubringAlgebra S K
    let e : AdicCompletion (maximalIdeal S) S ≃+* Vhat :=
      (standardDVRAdicCompletionEquivCompletionValuationSubring S K).toRingEquiv
    exact e.toMulEquiv.isDomain
      (standardDVFCompletionCompleteDVF S K).valuationSubring
  have hMappedCompletion :
      IsDomain (AdicCompletion mS S) := by
    rw [hmS]
    exact hDVRCompletion
  let eQuotient := (adicCompletionQuotientAlgEquiv mB I).toRingEquiv
  let : IsDomain (AdicCompletion mS S) := hMappedCompletion
  let : IsDomain (Bhat ⧸ I.map (algebraMap B Bhat)) :=
    eQuotient.toMulEquiv.isDomain (AdicCompletion mS S)
  exact (Ideal.Quotient.isDomain_iff_prime
    (I.map (algebraMap B Bhat))).mp inferInstance

/-- A regular pair stays regular and continues to generate the closed point
after maximal-adic completion.  Both parameters remain prime, and the
completed ring is a domain. -/
theorem maximalAdicCompletion_regularPair_geometry
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {x y : B}
    (hreg : IsRegular B [x, y])
    (hgen : Ideal.ofList [x, y] = maximalIdeal B) :
    let Bhat := AdicCompletion (maximalIdeal B) B
    IsDomain Bhat ∧
      IsRegular Bhat [algebraMap B Bhat x, algebraMap B Bhat y] ∧
      Ideal.ofList [algebraMap B Bhat x, algebraMap B Bhat y] =
        maximalIdeal Bhat ∧
      Prime (algebraMap B Bhat x) ∧
      Prime (algebraMap B Bhat y) := by
  dsimp only
  let Bhat := AdicCompletion (maximalIdeal B) B
  let : Module.FaithfullyFlat B Bhat :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hregHat :
      IsRegular Bhat [algebraMap B Bhat x, algebraMap B Bhat y] := by
    simpa only [List.map_cons, List.map_nil] using
      hreg.of_faithfullyFlat (S := Bhat)
  have hgenHat :
      Ideal.ofList [algebraMap B Bhat x, algebraMap B Bhat y] =
        maximalIdeal Bhat := by
    calc
      Ideal.ofList [algebraMap B Bhat x, algebraMap B Bhat y] =
          (Ideal.ofList [x, y]).map (algebraMap B Bhat) := by
        simpa only [List.map_cons, List.map_nil] using
          (Ideal.map_ofList (algebraMap B Bhat) [x, y]).symm
      _ = (maximalIdeal B).map (algebraMap B Bhat) := by rw [hgen]
      _ = maximalIdeal Bhat :=
        (AdicCompletion.maximalIdeal_eq_map (R := B)).symm
  have : IsNoetherianRing Bhat := AdicCompletion.isNoetherianRing (maximalIdeal B)
  exact ⟨isDomain_of_regularSystem _ hregHat hgenHat, hregHat, hgenHat,
    prime_of_mem_regularSystem hregHat hgenHat List.mem_cons_self,
    prime_of_mem_regularSystem hregHat hgenHat (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The first parameter remains prime after maximal-adic completion. -/
theorem prime_first_maximalAdicCompletion_of_regularPair
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    {x y : B}
    (hreg : IsRegular B [x, y])
    (hgen : Ideal.ofList [x, y] = maximalIdeal B) :
    Prime (algebraMap B (AdicCompletion (maximalIdeal B) B) x) := by
  exact (maximalAdicCompletion_regularPair_geometry hreg hgen).2.2.2.1

/-- Characteristic zero of a divisor quotient is preserved after extending
the divisor to the maximal-adic completion. -/
theorem charZero_quotient_mappedIdeal_maximalAdicCompletion
    {B : Type u} [CommRing B] [IsLocalRing B] [IsNoetherianRing B]
    (I : Ideal B) (hCharZero : CharZero (B ⧸ I)) :
    CharZero
      (AdicCompletion (maximalIdeal B) B ⧸
        I.map (algebraMap B
          (AdicCompletion (maximalIdeal B) B))) := by
  let Bhat := AdicCompletion (maximalIdeal B) B
  let : Module.FaithfullyFlat B Bhat :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let J : Ideal Bhat := I.map (algebraMap B Bhat)
  have hunder : J.comap (algebraMap B Bhat) = I :=
    Ideal.comap_map_eq_self_of_faithfullyFlat
      (A := B) (B := Bhat) I
  let : CharZero (B ⧸ J.comap (algebraMap B Bhat)) := by
    rw [hunder]
    exact hCharZero
  have htarget : CharZero (Bhat ⧸ J) :=
    charZero_of_injective_algebraMap
      (Ideal.algebraMap_quotient_injective
        (R := B) (A := Bhat) (I := J))
  simpa only [J] using htarget

/-- Association with a finite product is preserved by the canonical map to
the maximal-adic completion. -/
theorem associated_fintypeProduct_maximalAdicCompletion
    {B : Type u} [CommRing B] [IsLocalRing B]
    {ι : Type*} [Fintype ι]
    (f : B) (s : ι → B)
    (hAssoc : Associated f (∏ i, s i)) :
    Associated
      (algebraMap B (AdicCompletion (maximalIdeal B) B) f)
      (∏ i, algebraMap B (AdicCompletion (maximalIdeal B) B) (s i)) := by
  simpa only [map_prod] using
    hAssoc.map (algebraMap B (AdicCompletion (maximalIdeal B) B))

end EtaleFundamentalGroups.Kummer

end
