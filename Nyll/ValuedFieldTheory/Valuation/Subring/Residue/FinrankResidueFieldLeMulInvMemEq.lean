/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.DVRPrimesOverIntegralClosureEqRange
public import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR

public import StacksFrontier.AlgebraicGeometry.Chow.KeyLemma.NormalSymbol
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.RingTheory.Multiplicity
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Nyll.ValuedFieldTheory.Valuation.FiniteResidueExtension
import Nyll.ValuedFieldTheory.Valuation.Subring.Arithmetic.MemSubMemNonunits
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-!
# The residue degree at a Gauss valuation

Clear powers of the constant prime from the denominator of an integral
rational function. This identifies the image of the base valuation ring
in the residue field without using a Dedekind model. Lift a residue basis
simultaneously at the chosen valuation and a second extension. In the
equality case these lifts form a field basis. Normalizing its coordinates
then proves both the uniformizer assertion and uniqueness of the extension.
-/

@[expose] public section

namespace ValuationSubring
open Polynomial IntermediateField IsLocalRing Module

universe u

section Fractions

variable {R K F : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field F] [Algebra R F] [Algebra K F]
  [IsScalarTower R K F] {j : F} {π : R}

omit [IsPrincipalIdealRing R] in
private theorem rational_presentation {x : F} (hx : x ∈ K⟮j⟯) :
    ∃ p q : R[X], aeval j q ≠ 0 ∧ x * aeval j q = aeval j p := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact ⟨X, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one, aeval_X]⟩
  | algebraMap a =>
    obtain ⟨b, c, hc, ha⟩ := IsFractionRing.div_surjective R a
    have h : algebraMap R F c ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R K F]
      exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr
        (nonZeroDivisors.ne_zero hc))
    exact ⟨C b, C c, by rwa [aeval_C], by
      rw [← ha, map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
        aeval_C, aeval_C, div_mul_cancel₀ _ h]⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, q, hq, he⟩ := hx
    obtain ⟨r, s, hs, hf⟩ := hy
    exact ⟨p * s + r * q, q * s, by rw [map_mul]; exact mul_ne_zero hq hs, by
      rw [map_add, map_mul, map_mul, map_mul, ← he, ← hf]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, q, hq, he⟩ := hx
    obtain ⟨r, s, hs, hf⟩ := hy
    exact ⟨p * r, q * s, by rw [map_mul]; exact mul_ne_zero hq hs, by
      rw [map_mul, map_mul, ← he, ← hf]; ac_rfl⟩
  | inv x _ hx =>
    by_cases h : x = 0
    · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [h, inv_zero, zero_mul, map_zero]⟩
    obtain ⟨p, q, hq, he⟩ := hx
    exact ⟨q, p, by rw [← he]; exact mul_ne_zero h hq, by rw [← he, inv_mul_cancel_left₀ h]⟩

private def GaussUnits (V : ValuationSubring F) (j : F) (π : R) : Prop :=
  ∀ p : R[X], ¬ C π ∣ p → aeval j p ∈ V ∧ (aeval j p)⁻¹ ∈ V

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem eval_nonunit (ht : Transcendental R j) (V : ValuationSubring F)
    (hV : GaussUnits V j π) (p : R[X]) (hp : aeval j p ∈ V.nonunits) : C π ∣ p := by
  by_contra hn
  have hp0 : aeval j p ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp ht)).mpr
      (fun h ↦ hn (h.symm ▸ dvd_zero _))
  have h := V.mul_mem_nonunits hp (hV p hn).2
  rw [mul_inv_cancel₀ hp0, V.mem_nonunits_iff, map_one] at h
  exact lt_irrefl _ h

private theorem remove_parameter (ht : Transcendental R j) (hπ : Prime π)
    (V : ValuationSubring F) (hsmall : algebraMap R F π ∈ V.nonunits) (hV : GaussUnits V j π)
    {x : F} (hx : x ∈ K⟮j⟯) (hxV : x ∈ V) :
    ∃ p q : R[X], ¬ C π ∣ q ∧ x * aeval j q = aeval j p := by
  classical
  obtain ⟨p, q, hq, he⟩ := rational_presentation (R := R) hx
  have hq0 : q ≠ 0 := fun h ↦ hq (by rw [h, map_zero])
  have hfin : FiniteMultiplicity (C π) q :=
    FiniteMultiplicity.of_not_isUnit (Polynomial.prime_C_iff.mpr hπ).not_isUnit hq0
  obtain ⟨s, hs, hn⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hπ0 : algebraMap R F π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K F]
    exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _
      (IsFractionRing.injective R K)).mpr hπ.ne_zero)
  have cancel (n : ℕ) (t : R[X])
      (h : x * aeval j (C π ^ n * s) = aeval j t) :
      ∃ u : R[X], x * aeval j s = aeval j u := by
    induction n generalizing t with
    | zero => exact ⟨t, by rwa [pow_zero, one_mul] at h⟩
    | succ n ih =>
      rw [pow_succ', mul_assoc, map_mul, aeval_C, mul_left_comm] at h
      have ht' : aeval j t ∈ V.nonunits := by
        rw [← h]
        apply V.mul_mem_nonunits hsmall
        apply V.mul_mem _ _ hxV
        rw [map_mul, map_pow, aeval_C]
        exact V.mul_mem _ _ (pow_mem ((V.valuation_le_one_iff _).mp
          (V.mem_nonunits_iff.mp hsmall).le) _) (hV s hn).1
      obtain ⟨u, hu⟩ := eval_nonunit ht V hV t ht'
      rw [hu, map_mul (aeval j) (C π) u, aeval_C] at h
      exact ih u (mul_left_cancel₀ hπ0 h)
  rw [hs] at he
  obtain ⟨u, hu⟩ := cancel _ p he
  exact ⟨u, s, hn, hu⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem eval_reduction (V : ValuationSubring F)
    {k : Type*} [Field k] [Algebra k (ResidueField V)]
    (D : IntermediateField k (ResidueField V))
    (hbase : ∀ r : R, ∃ y : V, (y : F) = algebraMap R F r ∧ residue V y ∈ D)
    (z : V) (hz : residue V z ∈ D) (p : R[X]) :
    ∃ y : V, (y : F) = aeval (z : F) p ∧ residue V y ∈ D := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, hda⟩ := hp
    obtain ⟨b, hb, hdb⟩ := hq
    exact ⟨a + b, by rw [map_add, ← ha, ← hb]; rfl, by rw [map_add]; exact D.add_mem hda hdb⟩
  | monomial n a =>
    obtain ⟨b, hb, hdb⟩ := hbase a
    exact ⟨b * z ^ n, by rw [aeval_monomial, ← hb]; rfl, by
      rw [map_mul, map_pow]; exact D.mul_mem hdb (pow_mem hz _)⟩

end Fractions

section Coordinates

variable {E F k : Type*} [Field E] [Field F] [Algebra E F] [FiniteDimensional E F] [Field k]
  (V W : ValuationSubring F) [Algebra k (ResidueField V)]

private theorem simultaneous_lift
    (h : W.comap (algebraMap E F) = V.comap (algebraMap E F)) (b : ResidueField V) :
    ∃ y : V, residue V y = b ∧ (y : F) ∈ W := by
  classical
  let S : Finset (ValuationSubring F) := {V, W}
  let i : S := ⟨V, Finset.mem_insert_self _ _⟩
  let j : S := ⟨W, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have restricts (l : S) : l.val.comap (algebraMap E F) = V.comap (algebraMap E F) := by
    rcases Finset.mem_insert.mp l.property with he | he
    · rw [he]
    · rw [Finset.mem_singleton.mp he, h]
  have inc (l m : S) (hle : l.val ≤ m.val) : l = m :=
    Subtype.ext (eq_of_le_of_comap_eq hle ((restricts l).trans (restricts m).symm))
  let f : ∀ l : S, ResidueField l.val := Pi.single i b
  obtain ⟨y, hy, he⟩ := exists_forall_residue_eq (fun l : S ↦ l.val) inc f
  exact ⟨⟨y, hy i⟩, (he i).trans (by simp only [Pi.single_eq_same, f]), hy j⟩

private theorem coordinates (D : IntermediateField k (ResidueField V))
    (h : W.comap (algebraMap E F) = V.comap (algebraMap E F))
    (hD : ∀ a : V.comap (algebraMap E F), residue V (V.comapHom (algebraMap E F) a) ∈ D) :
    FiniteDimensional D (ResidueField V) ∧ finrank D (ResidueField V) ≤ finrank E F ∧
    (finrank E F ≤ finrank D (ResidueField V) →
      ∀ x : F, x ≠ 0 → ∃ a : E, ∃ y ∈ W, V.valuation y = 1 ∧ x = algebraMap E F a * y) := by
  classical
  let O := V.comap (algebraMap E F)
  let f := V.comapHom (algebraMap E F)
  let reduce : O →+* D := ((residue V).comp f).codRestrict D.toSubalgebra.toSubring hD
  let I := Basis.ofVectorSpaceIndex D (ResidueField V)
  let b : Basis I D (ResidueField V) := Basis.ofVectorSpace D (ResidueField V)
  choose y hy hyW using fun i : I ↦ simultaneous_lift V W h (b i)
  let z (i : I) := (y i : F)
  have detect {J : Type _} [Fintype J] (e : J → I) (he : Function.Injective e)
      (c : J → O) (hc : (∑ j, (c j : E) • z (e j)) ∈ V.nonunits) :
      ∀ j, reduce (c j) = 0 := by
    let u : V := ∑ j, f (c j) * y (e j)
    have hu : (u : F) ∈ V.nonunits := by
      change V.subtype u ∈ V.nonunits
      unfold u
      rw [map_sum]
      simp only [Algebra.smul_def] at hc
      exact hc
    have hr := (residue_eq_zero_iff u).mpr (V.coe_mem_nonunits_iff.mp hu)
    unfold u at hr
    simp only [map_sum, map_mul, hy] at hr
    apply Fintype.linearIndependent_iff.mp (b.linearIndependent.comp e he) (fun j ↦ reduce (c j))
    simp only [Function.comp_apply, Algebra.smul_def]
    exact hr
  have li : LinearIndependent E z := by
    apply O.linearIndependent_of_residue_relations
    intro s c hc i
    have hzero : (∑ l : s, (c l : E) • z (l : I)) ∈ V.nonunits := by
      rw [hc]; exact V.nonunits.zero_mem
    have hr := detect (fun l : s ↦ (l : I)) Subtype.val_injective c hzero i
    have hz : residue V (f (c i)) = 0 := congrArg Subtype.val hr
    have hm := (V.valuation_lt_one_iff _).mp ((residue_eq_zero_iff _).mp hz)
    exact (residue_eq_zero_iff _).mpr ((O.valuation_lt_one_iff _).mpr
      ((V.valuation_comap_isEquiv (algebraMap E F)).lt_one_iff_lt_one.mp hm))
  have : Finite I := li.finite
  let : Fintype I := Fintype.ofFinite I
  have hd : finrank D (ResidueField V) = Fintype.card I := finrank_eq_card_basis b
  have hle := li.fintype_card_le_finrank
  refine ⟨b.finiteDimensional_of_finite, hd.trans_le hle, ?_⟩
  intro hdeg x hx
  have : Nonempty I := b.index_nonempty
  have hspan := li.span_eq_top_of_card_eq_finrank (le_antisymm hle (hdeg.trans_eq hd))
  have hx' : x ∈ Submodule.span E (Set.range z) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hx'
  have han : a ≠ 0 := by
    rintro rfl
    apply hx
    rw [← ha]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp han
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ (fun j ↦ O.valuation (a j))
    ⟨i, Finset.mem_univ i⟩
  have hl0 := (O.valuation.pos_iff.mpr (show a i ≠ 0 from hi)).trans_le (hl i (Finset.mem_univ i))
  have hl' := O.valuation.pos_iff.mp hl0
  let c (j : I) : O := ⟨a j / a l, (O.valuation_le_one_iff _).mp (by
    rw [map_div₀, div_le_one₀ hl0]
    exact hl j (Finset.mem_univ j))⟩
  let w := ∑ j, (c j : E) • z j
  have hw (U : ValuationSubring F) (hU : U.comap (algebraMap E F) = O)
      (hz : ∀ j, z j ∈ U) : w ∈ U := by
    apply sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact U.mul_mem _ _ ((algebraMap_mem_iff_of_comap_eq hU _).mpr (c j).property) (hz j)
  refine ⟨a l, w, hw W h hyW, ?_, ?_⟩
  · refine le_antisymm ((V.valuation_le_one_iff _).mpr (hw V rfl fun j ↦ (y j).property)) ?_
    apply le_of_not_gt
    intro hlt
    have hn := detect id Function.injective_id c (V.mem_nonunits_iff.mpr hlt) l
    have he : c l = 1 := Subtype.ext (div_self hl')
    rw [he, map_one] at hn
    exact one_ne_zero hn
  · rw [← ha, ← Algebra.smul_def]
    unfold w
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_smul, show a l * (c j : E) = a j from mul_div_cancel₀ _ hl']

end Coordinates

/-- The degree bound and its equality case at the Gauss place of a simple extension. -/
theorem finrank_residueField_le_and_forall_mul_inv_mem_and_forall_eq_of_gauss
    (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (K₀ : Type u) [Field K₀] [Algebra R K₀] [IsFractionRing R K₀]
    (F : Type u) [Field F] [Algebra R F] [Algebra K₀ F] [IsScalarTower R K₀ F]
    (j : F) (htj : Transcendental R j)
    (hFD : FiniteDimensional ↥(IntermediateField.adjoin K₀ ({j} : Set F)) F)
    (_hsep : Algebra.IsSeparable ↥(IntermediateField.adjoin K₀ ({j} : Set F)) F)
    (ϖ : R) (hϖ : Prime ϖ)
    (V : ValuationSubring F)
    (hRV : ∀ r : R, algebraMap R F r ∈ V) (hϖV : algebraMap R F ϖ ∈ V.nonunits)
    (hjV : ∀ P : Polynomial R, ¬ (Polynomial.C ϖ ∣ P) →
      Polynomial.aeval j P ∈ V ∧ (Polynomial.aeval j P)⁻¹ ∈ V)
    (𝔽 : Type u) [Field 𝔽] [Algebra R 𝔽] (_h𝔽 : Function.Surjective (algebraMap R 𝔽))
    [Algebra 𝔽 (IsLocalRing.ResidueField ↥V)]
    (hcomp : ∀ r : R, algebraMap 𝔽 (IsLocalRing.ResidueField ↥V) (algebraMap R 𝔽 r) =
      IsLocalRing.residue ↥V ⟨algebraMap R F r, hRV r⟩)
    (jV : ↥V) (hjV' : (jV : F) = j) :
    FiniteDimensional
        ↥(IntermediateField.adjoin 𝔽 ({IsLocalRing.residue ↥V jV} : Set (IsLocalRing.ResidueField
          ↥V)))
        (IsLocalRing.ResidueField ↥V) ∧
    Module.finrank
        ↥(IntermediateField.adjoin 𝔽 ({IsLocalRing.residue ↥V jV} : Set (IsLocalRing.ResidueField
          ↥V)))
        (IsLocalRing.ResidueField ↥V) ≤
      Module.finrank ↥(IntermediateField.adjoin K₀ ({j} : Set F)) F ∧
    (Module.finrank ↥(IntermediateField.adjoin K₀ ({j} : Set F)) F ≤
        Module.finrank
          ↥(IntermediateField.adjoin 𝔽 ({IsLocalRing.residue ↥V jV} : Set (IsLocalRing.ResidueField
            ↥V)))
          (IsLocalRing.ResidueField ↥V) →
      (∀ f : F, f ∈ V.nonunits → f * (algebraMap R F ϖ)⁻¹ ∈ V) ∧
      (∀ V' : ValuationSubring F, (∀ r : R, algebraMap R F r ∈ V') → algebraMap R F ϖ ∈ V'.nonunits
        →
        (∀ P : Polynomial R, ¬ (Polynomial.C ϖ ∣ P) → Polynomial.aeval j P ∈ V' ∧ (Polynomial.aeval
          j P)⁻¹ ∈ V') → V' = V)) := by
  let E := K₀⟮j⟯
  let D := 𝔽⟮residue V jV⟯
  have : FiniteDimensional E F := hFD
  have nonzero (q : R[X]) (hq : ¬ C ϖ ∣ q) : aeval j q ≠ 0 :=
    (map_ne_zero_iff _ (transcendental_iff_injective.mp htj)).mpr
      (fun h ↦ hq (h.symm ▸ dvd_zero _))
  have mem (W : ValuationSubring F) (hR : ∀ r : R, algebraMap R F r ∈ W)
      (hu : GaussUnits W j ϖ) (p : R[X]) : aeval j p ∈ W := by
    have hm : j ∈ W := by
      rw [← aeval_X (R := R) j]
      refine (hu X fun h ↦ hϖ.not_isUnit (isUnit_of_dvd_one ?_)).1
      simpa only [coeff_X_one] using (C_dvd_iff_dvd_coeff _ _).mp h 1
    induction p using Polynomial.induction_on' with
    | monomial n a => rw [aeval_monomial]; exact W.mul_mem _ _ (hR a) (pow_mem hm _)
    | add _ _ ha hb => rw [map_add]; exact W.add_mem _ _ ha hb
  have hD : ∀ a : V.comap (algebraMap E F), residue V (V.comapHom (algebraMap E F) a) ∈ D := by
    intro a
    obtain ⟨p, q, hq, he⟩ := remove_parameter htj hϖ V hϖV hjV (a : E).property a.property
    have hred (t : R[X]) : ∃ b : V, (b : F) = aeval j t ∧ residue V b ∈ D := by
      rw [← hjV']
      refine eval_reduction V D ?_ jV (mem_adjoin_simple_self 𝔽 _) t
      intro r
      exact ⟨⟨algebraMap R F r, hRV r⟩, rfl, by rw [← hcomp]; exact D.algebraMap_mem _⟩
    obtain ⟨b, hb, hdb⟩ := hred p
    obtain ⟨d, hd, hdd⟩ := hred q
    have hd0 : residue V d ≠ 0 := by
      intro hz
      have hn := V.coe_mem_nonunits_iff.mpr ((residue_eq_zero_iff _).mp hz)
      rw [hd] at hn
      exact hq (eval_nonunit htj V hjV q hn)
    have he' : V.comapHom (algebraMap E F) a * d = b := by
      apply V.subtype_injective
      simp only [map_mul, ValuationSubring.subtype_apply, hd, hb]
      exact he
    rw [show residue V (V.comapHom (algebraMap E F) a) = residue V b / residue V d from
      (eq_div_iff hd0).mpr (by rw [← map_mul, he'])]
    exact div_mem hdb hdd
  obtain ⟨hfin, hle, hcoord⟩ := coordinates V V D (E := E) rfl hD
  refine ⟨hfin, hle, fun heq ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, zero_mul]; exact zero_mem _
    obtain ⟨a, y, hy, hy1, rfl⟩ := hcoord heq x hx0
    rw [V.mem_nonunits_iff, map_mul, hy1, mul_one] at hx
    have ha := V.mem_nonunits_iff.mpr hx
    obtain ⟨p, q, hq, he⟩ := remove_parameter htj hϖ V hϖV hjV a.property (V.nonunits_le ha)
    have hp : aeval j p ∈ V.nonunits := he ▸ V.mul_mem_nonunits ha (hjV q hq).1
    obtain ⟨r, hr⟩ := eval_nonunit htj V hjV p hp
    rw [hr, map_mul, aeval_C] at he
    have hπ : algebraMap R F ϖ ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R K₀ F]
      exact (_root_.map_ne_zero _).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective R K₀)).mpr hϖ.ne_zero)
    have hdiv : algebraMap E F a * y * (algebraMap R F ϖ)⁻¹ =
        aeval j r * (aeval j q)⁻¹ * y := by
      rw [show algebraMap E F a = algebraMap R F ϖ * aeval j r / aeval j q from
        (eq_div_iff (nonzero q hq)).mpr he]
      rw [div_eq_mul_inv, mul_assoc (algebraMap R F ϖ), mul_assoc (algebraMap R F ϖ),
        mul_comm _ (algebraMap R F ϖ)⁻¹, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
    rw [hdiv]
    exact V.mul_mem _ _ (V.mul_mem _ _ (mem V hRV hjV r) (hjV q hq).2) hy
  · intro W hRW hπW huW
    have incl (U T : ValuationSubring F) (hs : algebraMap R F ϖ ∈ U.nonunits)
        (hU : GaussUnits U j ϖ) (hT : GaussUnits T j ϖ)
        (hR : ∀ r : R, algebraMap R F r ∈ T) :
        U.comap (algebraMap E F) ≤ T.comap (algebraMap E F) := by
      intro a ha
      obtain ⟨p, q, hq, he⟩ := remove_parameter htj hϖ U hs hU a.property ha
      change (a : F) ∈ T
      rw [show (a : F) = aeval j p / aeval j q from (eq_div_iff (nonzero q hq)).mpr he,
        div_eq_mul_inv]
      exact T.mul_mem _ _ (mem T hR hT p) (hT q hq).2
    have hover : W.comap (algebraMap E F) = V.comap (algebraMap E F) :=
      le_antisymm (incl W V hπW huW hjV hRV) (incl V W hϖV hjV huW hRW)
    apply Eq.symm
    refine eq_of_le_of_comap_eq ?_ hover.symm
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact zero_mem _
    obtain ⟨a, y, hy, hy1, rfl⟩ := (coordinates V W D hover hD).2.2 heq x hx0
    rw [← V.valuation_le_one_iff, map_mul, hy1, mul_one] at hx
    exact W.mul_mem _ _ ((algebraMap_mem_iff_of_comap_eq hover a).mpr
      ((V.valuation_le_one_iff _).mp hx)) hy

end ValuationSubring
