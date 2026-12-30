/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.PlaceExtension
public import Nyll.AlgebraicCurves.Places.ConstantExtension.OrdAlgebraMapEqMulOrdConstantExtension
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
import Nyll.AlgebraicCurves.Places.Restriction.RestrictEq

/-!
# Transport of a ramification exponent from a fixed field

First lift the chosen place and take its inverse image on the original field.
The fixed-field DVR prevents this inverse image from being trivial. Conjugacy
then identifies the ideal of a parameter before extension of constants.
-/

public section

open AlgebraicCurve
open scoped Pointwise

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_place_comap_eq_and_ord_eq_mul_ord_of_forall_smul_maximalIdeal_map_eq_pow
namespace AlgebraicCurve.Place.ConjugateCore

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_eq_of_span_eq_pow' (v : Place K F) {f : ↥v.toValuationSubring} {n : ℕ}
    (h : Ideal.span {f} = IsLocalRing.maximalIdeal ↥v.toValuationSubring ^ n) : v.ord (f : F) = n
      :=
  v.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal h

end AlgebraicCurve.Place.ConjugateCore
end Place_exists_place_comap_eq_and_ord_eq_mul_ord_of_forall_smul_maximalIdeal_map_eq_pow
end AlgebraicCurves.Places.Proofs

namespace AlgebraicCurve.Place

private theorem exchange_generators {A B L : Type*} [Field A] [Field B] [Field L]
    [Algebra A L] [Algebra B L]
    (h : Algebra.adjoin A (Set.range (algebraMap B L)) = ⊤) :
    Algebra.adjoin B (Set.range (algebraMap A L)) = ⊤ := by
  apply top_unique
  intro z _
  change z ∈ Subsemiring.closure (Set.range (algebraMap B L) ∪ Set.range (algebraMap A L))
  rw [Set.union_comm]
  change z ∈ Algebra.adjoin A (Set.range (algebraMap B L))
  rw [h]
  exact Algebra.mem_top

private theorem proper_of_discrete {L : Type*} [Field L]
    (B : ValuationSubring L) [IsDiscreteValuationRing B] : B ≠ ⊤ := by
  intro all
  have onto : Function.Surjective B.subtype :=
    fun x => ⟨⟨x, by rw [all]; exact ValuationSubring.mem_top _⟩, rfl⟩
  let e := RingEquiv.ofBijective B.subtype ⟨Subtype.val_injective, onto⟩
  exact IsDiscreteValuationRing.not_isField B (e.toMulEquiv.isField (Field.toIsField L))

theorem exists_place_comap_eq_and_ord_eq_mul_ord_of_forall_smul_maximalIdeal_map_eq_pow
    {κ k F 𝓕 F' : Type*} [Field κ] [Field k] [Field F] [Field 𝓕] [Field F']
    [Algebra κ k] [Algebra.IsAlgebraic κ k] [Algebra.IsSeparable κ k] [Algebra κ F] [Algebra k 𝓕]
      [Algebra k F']
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G F] [FaithfulSMul G F]
    (hGκ : ∀ (g : G) (c : κ), g • algebraMap κ F c = algebraMap κ F c)
    (P : ValuationSubring F) [IsDiscreteValuationRing ↥P] (hκP : ∀ c : κ, algebraMap κ F c ∈ P)
    (n : ℕ)
    [IsDiscreteValuationRing ↥(P.comap (FixedPoints.subfield G F).subtype)]
    (hcoreG : ∀ (g : G) (Q : ValuationSubring F), Q = g • P →
      ∀ (j : ↥(P.comap (FixedPoints.subfield G F).subtype) →+* ↥Q),
      (∀ r, ((j r : ↥Q) : F) = ((r : ↥(FixedPoints.subfield G F)) : F)) →
      Ideal.map j (IsLocalRing.maximalIdeal ↥(P.comap (FixedPoints.subfield G F).subtype))
        = IsLocalRing.maximalIdeal ↥Q ^ n)
    (htrans : ∀ Q : ValuationSubring F, Q ≠ ⊤ →
      (∀ e : ↥(FixedPoints.subfield G F), (e : F) ∈ Q ↔ (e : F) ∈ P) → ∃ g : G, Q = g • P)
    (θE : ↥(FixedPoints.subfield G F) →+* 𝓕) (φ : F →+* F') (ι : 𝓕 →+* F')
    (hsq : ∀ e : ↥(FixedPoints.subfield G F), ι (θE e) = φ (e : F))
    (hθEκ : ∀ c : κ, θE ⟨algebraMap κ F c, fun g => hGκ g c⟩ = algebraMap k 𝓕 (algebraMap κ k c))
    (hφκ : ∀ c : κ, φ (algebraMap κ F c) = algebraMap k F' (algebraMap κ k c))
    (hιk : ∀ c : k, ι (algebraMap k 𝓕 c) = algebraMap k F' c)
    (hgen𝓕 : Algebra.adjoin k (Set.range θE) = ⊤)
    (hgenF' : Algebra.adjoin k (Set.range φ) = ⊤)
    (hfinsep : letI := ι.toAlgebra; FiniteDimensional 𝓕 F' ∧ Algebra.IsSeparable 𝓕 F')
    (w : Place k 𝓕) (hw : ∀ e : ↥(FixedPoints.subfield G F), θE e ∈ w.toValuationSubring ↔ (e : F)
      ∈ P) :
    ∃ x' : Place k F',
      (∀ f : 𝓕, ι f ∈ x'.toValuationSubring ↔ f ∈ w.toValuationSubring) ∧
      ∀ f : 𝓕, x'.ord (ι f) = n * w.ord f := by
  let : Algebra 𝓕 F' := ι.toAlgebra
  let : FiniteDimensional 𝓕 F' := hfinsep.1
  have : IsScalarTower k 𝓕 F' := IsScalarTower.of_algebraMap_eq fun c => (hιk c).symm
  obtain ⟨W, rfl⟩ := w.exists_restrict_eq (M := F')
  refine ⟨W, fun _ => Iff.rfl, ?_⟩
  let E := FixedPoints.subfield G F
  let B := P.comap E.subtype
  let Q := W.toValuationSubring.comap φ
  have same (z : E) : (z : F) ∈ Q ↔ (z : F) ∈ P := by
    change φ (z : F) ∈ W.toValuationSubring ↔ _
    rw [← hsq]
    exact hw z
  have proper : Q ≠ ⊤ := by
    intro all
    apply proper_of_discrete B
    apply top_unique
    intro z _
    exact (same z).mp (by rw [all]; exact ValuationSubring.mem_top _)
  obtain ⟨g, hg⟩ := htrans Q proper same
  let j : B →+* Q := (E.subtype.comp B.subtype).codRestrict Q.toSubring
    (fun z => (same z.val).mpr z.property)
  have power : Ideal.map j (IsLocalRing.maximalIdeal B) = IsLocalRing.maximalIdeal Q ^ n :=
    hcoreG g Q hg j (fun _ => rfl)
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible B
  have mapped : Ideal.span {j t} = IsLocalRing.maximalIdeal Q ^ n := by
    simpa only [ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] using power
  let : Algebra κ E :=
    ((algebraMap κ F).codRestrict E.toSubring (fun a g => hGκ g a)).toAlgebra
  let v : Place κ E := ⟨B, hκP, proper_of_discrete B, inferInstance⟩
  let u : Place κ F :=
    ⟨Q, fun a => by
      change φ (algebraMap κ F a) ∈ W.toValuationSubring
      rw [hφκ]
      exact W.algebraMap_mem' _, proper, W.isPrincipalIdealRing_comap_of_ne_top φ proper⟩
  let : Algebra E 𝓕 := θE.toAlgebra
  let : Algebra F F' := φ.toAlgebra
  let : Algebra κ 𝓕 := ((algebraMap k 𝓕).comp (algebraMap κ k)).toAlgebra
  let : Algebra κ F' := ((algebraMap k F').comp (algebraMap κ k)).toAlgebra
  have : IsScalarTower κ E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ k 𝓕 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ k F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ E 𝓕 := IsScalarTower.of_algebraMap_eq fun a => (hθEκ a).symm
  have : IsScalarTower κ F F' := IsScalarTower.of_algebraMap_eq fun a => (hφκ a).symm
  exact ord_algebraMap_eq_mul_ord_of_constant_extension
    (k := κ) (K := k) (E := E) (F := F) (E' := 𝓕) (F' := F')
    (fun z => (hsq z).symm)
    (exchange_generators (A := k) (B := E) hgen𝓕)
    (exchange_generators (A := k) (B := F) hgenF')
    u v W (W.restrict 𝓕) rfl (ValuationSubring.ext _ _ hw) rfl n t.val
    (v.ord_coe_irreducible ht) (u.ord_coe_eq_of_span_singleton_eq_pow_maximalIdeal mapped)

end AlgebraicCurve.Place
