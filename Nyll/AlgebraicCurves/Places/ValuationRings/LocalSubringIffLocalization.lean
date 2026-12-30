/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Mathlib.RingTheory.Ideal.Nonunits

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Evaluation on a localized ring

Detect units after localization by clearing a denominator. On the unlocalized
ring the centre is computed by reducing evaluation modulo the maximal ideal
of the constants, using that every class modulo the proposed centre is constant.
-/

public section

namespace AlgebraicCurves.Places.Proofs.Place_forall_localSubring_iff_forall_localization

open AlgebraicCurve IsLocalRing

namespace Ws33.Core

variable {L F : Type*} [Field L] [Field F] [Algebra L F]

theorem evalAt_zero (P : Place L F) : P.evalAt (0 : F) = 0 :=
  (congrArg P.evalAt (map_zero (algebraMap L F)).symm).trans (P.evalAt_algebraMap 0)

theorem ord_eq_zero_of_evalAt_ne_zero (v : Place L F)
    {f : F} (hf : f ∈ v.toValuationSubring) (hne : v.evalAt f ≠ 0) : v.ord f = 0 := by
  refine le_antisymm ?_ (v.ord_nonneg_of_mem hf)
  exact le_of_not_gt fun pos => hne (v.evalAt_eq_zero_of_ord_pos
    (fun e => hne ((congrArg v.evalAt e).trans (evalAt_zero v))) pos)

theorem inv_mem_and_evalAt_inv (P : Place L F) (hP : P.IsRational) {f : F} (hf : f ∈
  P.toValuationSubring)
    (hne : P.evalAt f ≠ 0) : f⁻¹ ∈ P.toValuationSubring ∧ P.evalAt f⁻¹ = (P.evalAt f)⁻¹ := by
  have zero := ord_eq_zero_of_evalAt_ne_zero P hf hne
  refine ⟨P.integral_iff_order.mpr ?_,
    P.evalAt_inv hP (fun e => hne ((congrArg P.evalAt e).trans (evalAt_zero P))) zero⟩
  rw [P.ord_inv, zero, neg_zero]

private theorem hasInverse (R : Subring F) (x : R) :
    IsUnit x ↔ ∃ g ∈ R, (x : F) * g = 1 := by
  rw [isUnit_iff_exists_inv]
  exact ⟨fun ⟨g, e⟩ => ⟨g, g.property, congrArg Subtype.val e⟩,
    fun ⟨g, hg, e⟩ => ⟨⟨g, hg⟩, Subtype.ext e⟩⟩

end Ws33.Core

open Ws33.Core in
theorem Ws33.Core.core_one
    {L F : Type*} [Field L] [Field F] [Algebra L F] (A : ValuationSubring L)
    (T : Subring F) (𝔭 : Ideal ↥T) (Lx : Subring F)
    (hLx : ∀ f : F, f ∈ Lx ↔ ∃ b c : ↥T, c ∉ 𝔭 ∧ f * (c : F) = (b : F))
    (P : Place L F) (hP : P.IsRational) :
    (∀ t : ↥T, (t : F) ∈ P.toValuationSubring ∧
        ∃ h : P.evalAt (t : F) ∈ A, (IsUnit (⟨P.evalAt (t : F), h⟩ : ↥A) ↔ t ∉ 𝔭)) ↔
    (∀ f : F, f ∈ Lx → f ∈ P.toValuationSubring ∧
        ∃ h : P.evalAt f ∈ A, (IsUnit (⟨P.evalAt f, h⟩ : ↥A) ↔ ∃ g ∈ Lx, f * g = 1)) := by
  obtain ⟨_, d, hd, _⟩ := (hLx 1).mp Lx.one_mem
  let i : T →+* Lx := T.subtype.codRestrict Lx fun t =>
    (hLx _).mpr ⟨t * d, d, hd, rfl⟩
  have test (t : T) : IsUnit (i t) ↔ t ∉ 𝔭 := by
    rw [hasInverse]
    constructor
    · rintro ⟨g, hg, inv⟩ bad
      obtain ⟨b, c, hc, e⟩ := (hLx _).mp hg
      have eq : t * b = c := by
        apply Subtype.ext
        change (i t : F) * (b : F) = (c : F)
        rw [← e, ← mul_assoc, inv, one_mul]
      exact hc (eq ▸ 𝔭.mul_mem_right b bad)
    · intro good
      have nz : (t : F) ≠ 0 := fun zero => good
        ((show t = 0 from Subtype.ext zero).symm ▸ 𝔭.zero_mem)
      exact ⟨(t : F)⁻¹, (hLx _).mpr ⟨1, t, good, inv_mul_cancel₀ nz⟩, mul_inv_cancel₀ nz⟩
  constructor
  · intro regular f hf
    obtain ⟨b, c, hc, relation⟩ := (hLx f).mp hf
    obtain ⟨regB, valB, unitB⟩ := regular b
    obtain ⟨regC, valC, unitC⟩ := regular c
    have u := unitC.mpr hc
    have nz : P.evalAt (c : F) ≠ 0 := (u.map A.subtype).ne_zero
    obtain ⟨regInv, evalInv⟩ := inv_mem_and_evalAt_inv P hP regC nz
    have value : f = (b : F) / (c : F) := (eq_div_iff
      (fun zero => nz ((congrArg P.evalAt zero).trans (evalAt_zero P)))).mpr relation
    rw [div_eq_mul_inv] at value
    have reg : f ∈ P.toValuationSubring := value.symm ▸ mul_mem regB regInv
    have val : P.evalAt f ∈ A := by
      rw [value, P.evalAt_mul hP regB regInv, evalInv]
      exact mul_mem valB (Submonoid.inv_mem_of_isUnit (S := A) u)
    refine ⟨reg, val, ?_⟩
    let x : Lx := ⟨f, hf⟩
    let y : A := ⟨P.evalAt f, val⟩
    let z : A := ⟨P.evalAt (c : F), valC⟩
    have num : x * i c = i b := Subtype.ext relation
    have valNum : y * z = ⟨P.evalAt (b : F), valB⟩ :=
      Subtype.ext ((P.evalAt_mul hP reg regC).symm.trans (congrArg P.evalAt relation))
    have criterion : IsUnit (y * z) ↔ IsUnit (x * i c) := by
      rw [valNum, unitB, num, test]
    rw [(Commute.all y z).isUnit_mul_iff, (Commute.all x (i c)).isUnit_mul_iff,
      and_iff_left u, and_iff_left ((test c).mpr hc)] at criterion
    exact criterion.trans (hasInverse Lx x)
  · intro regular t
    obtain ⟨reg, val, unit⟩ := regular _ (i t).property
    exact ⟨reg, val, unit.trans ((hasInverse Lx (i t)).symm.trans (test t))⟩

namespace Ws33.Core

variable {L F : Type*} [Field L] [Field F] [Algebra L F]

theorem evalAt_add_of_mem (v : Place L F) (hv : v.IsRational) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.evalAt (f + g) = v.evalAt f + v.evalAt g :=
  map_add (v.regularEvaluation hv) ⟨f, hf⟩ ⟨g, hg⟩

theorem evalAt_neg_of_mem (v : Place L F) (hv : v.IsRational) {f : F} (hf : f ∈
  v.toValuationSubring) :
    v.evalAt (-f) = -v.evalAt f :=
  map_neg (v.regularEvaluation hv) ⟨f, hf⟩

theorem evalAt_sub_of_mem (v : Place L F) (hv : v.IsRational) {f g : F}
    (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    v.evalAt (f - g) = v.evalAt f - v.evalAt g :=
  map_sub (v.regularEvaluation hv) ⟨f, hf⟩ ⟨g, hg⟩

/-- Test containment on generators, including for subrings defined on the
subtype of the generated ring. -/
private theorem onGenerators (s : Set F) (T : Subring F) (gen : T = Subring.closure s)
    (B : Subring T) (h : ∀ t : T, (t : F) ∈ s → t ∈ B) (t : T) : t ∈ B := by
  have incl : T ≤ B.map T.subtype := by
    calc
      T = Subring.closure s := gen
      _ ≤ B.map T.subtype := Subring.closure_le.mpr fun x hx =>
        ⟨⟨x, gen.symm ▸ Subring.subset_closure hx⟩, h _ hx, rfl⟩
  obtain ⟨b, hb, eq⟩ := incl t.property
  exact (show b = t from Subtype.ext eq) ▸ hb

end Ws33.Core

open Ws33.Core in
theorem Ws33.Core.core_two
    {L F : Type*} [Field L] [Field F] [Algebra L F] (A : ValuationSubring L)
    (N₀ : Subring F) [IsLocalRing ↥N₀] (C' : Subring L) (hC'A : ∀ c : L, c ∈ C' → c ∈ A)
    (hconst : ∀ g : ↥N₀, ∃ (o : ↥C') (h : algebraMap L F (o : L) ∈ N₀), ¬ IsUnit (g - ⟨_, h⟩))
    (T : Subring F) (hT : T = Subring.closure ((N₀ : Set F) ∪ Set.range (fun a : ↥A => algebraMap L
      F (a : L))))
    (𝔭 : Ideal ↥T)
    (h𝔭 : 𝔭 = Ideal.span ({t : ↥T | ∃ f : ↥N₀, ¬ IsUnit f ∧ (t : F) = (f : F)} ∪
      {t : ↥T | ∃ a : ↥A, a ∈ maximalIdeal ↥A ∧ (t : F) = algebraMap L F (a : L)}))
    (P : Place L F) (hP : P.IsRational) :
    ((∀ f : F, f ∈ N₀ → f ∈ P.toValuationSubring) ∧
      (∀ f : ↥N₀, ¬ IsUnit f → ∃ h : P.evalAt (f : F) ∈ A, (⟨P.evalAt (f : F), h⟩ : ↥A) ∈
        maximalIdeal ↥A)) ↔
    (∀ t : ↥T, (t : F) ∈ P.toValuationSubring ∧
        ∃ h : P.evalAt (t : F) ∈ A, (IsUnit (⟨P.evalAt (t : F), h⟩ : ↥A) ↔ t ∉ 𝔭)) := by
  have fromN : N₀ ≤ T := by
    rw [hT]
    exact fun _ h => Subring.subset_closure (Or.inl h)
  have fromA (a : A) : algebraMap L F (a : L) ∈ T := by
    rw [hT]
    exact Subring.subset_closure (Or.inr ⟨a, rfl⟩)
  let const : A →+* T := ((algebraMap L F).comp A.subtype).codRestrict T fromA
  constructor
  · rintro ⟨reg, vanishes⟩
    have incl : T ≤ P.toValuationSubring.toSubring := by
      rw [hT, Subring.closure_le]
      rintro y (hy | ⟨a, rfl⟩)
      · exact reg y hy
      · exact P.algebraMap_mem' _
    let E : T →+* L := (P.regularEvaluation hP).comp
      (T.subtype.codRestrict P.toValuationSubring.toSubring fun t => incl t.property)
    let π := Ideal.Quotient.mk 𝔭
    let B := A.toSubring.comap E ⊓ ((π.comp const).range.comap π)
    have lifts : ∀ t : T, t ∈ B := by
      apply onGenerators _ T hT
      rintro t (h | ⟨a, e⟩)
      · let f : N₀ := ⟨t, h⟩
        obtain ⟨o, ho, bad⟩ := hconst f
        let a : A := ⟨o, hC'A _ o.property⟩
        have diff : t - const a ∈ 𝔭 := by
          rw [h𝔭]
          exact Ideal.subset_span (Or.inl ⟨f - ⟨_, ho⟩, bad, rfl⟩)
        have integral : E (t - const a) ∈ A := (vanishes _ bad).choose
        rw [map_sub] at integral
        have ea : E (const a) = (a : L) := P.evalAt_algebraMap _
        have mem := add_mem integral (ea.symm ▸ a.property : E (const a) ∈ A)
        rw [sub_add_cancel] at mem
        exact ⟨mem, a, (Ideal.Quotient.eq.mpr diff).symm⟩
      · have eq : const a = t := Subtype.ext e
        have ea : E t = (a : L) := (congrArg E eq.symm).trans (P.evalAt_algebraMap _)
        have mem : E t ∈ A := ea.symm ▸ a.property
        exact ⟨mem, a, congrArg π eq⟩
    let ev : T →+* A := E.codRestrict A.toSubring fun t => (lifts t).1
    have split (a : A) : ev (const a) = a := Subtype.ext (P.evalAt_algebraMap _)
    let J := (maximalIdeal A).comap ev
    have le : 𝔭 ≤ J := by
      rw [h𝔭, Ideal.span_le]
      rintro t (⟨f, bad, eq⟩ | ⟨a, ha, eq⟩)
      · obtain ⟨h, hm⟩ := vanishes f bad
        have same : ev t = ⟨_, h⟩ := Subtype.ext (congrArg P.evalAt eq)
        change ev t ∈ maximalIdeal A
        rw [same]
        exact hm
      · have same : t = const a := Subtype.ext eq
        change ev t ∈ maximalIdeal A
        rw [same, split]
        exact ha
    have rev : J ≤ 𝔭 := by
      intro t ht
      obtain ⟨a, eq⟩ := (lifts t).2
      have diff : const a - t ∈ 𝔭 := Ideal.Quotient.eq.mp eq
      have ha := J.add_mem (le diff) ht
      rw [sub_add_cancel] at ha
      change ev (const a) ∈ maximalIdeal A at ha
      rw [split] at ha
      have mem : const a ∈ 𝔭 := by
        rw [h𝔭]
        exact Ideal.subset_span (Or.inr ⟨a, ha, rfl⟩)
      have total := 𝔭.sub_mem mem diff
      rwa [sub_sub_cancel] at total
    intro t
    refine ⟨incl t.property, (lifts t).1, ?_⟩
    change IsUnit (ev t) ↔ t ∉ 𝔭
    rw [le_antisymm le rev]
    exact IsLocalRing.notMem_maximalIdeal.symm
  · intro test
    refine ⟨fun y hy => (test ⟨y, fromN hy⟩).1, fun f bad => ?_⟩
    let t : T := ⟨f, fromN f.property⟩
    have mem : t ∈ 𝔭 := by
      rw [h𝔭]
      exact Ideal.subset_span (Or.inl ⟨f, bad, rfl⟩)
    obtain ⟨_, val, unit⟩ := test t
    exact ⟨val, (IsLocalRing.mem_maximalIdeal _).mpr fun hu => unit.mp hu mem⟩

theorem Ws33.Core.core_two_fid
    {L F : Type*} [Field L] [Field F] [Algebra L F] (A : ValuationSubring L)
    (N₀ : Subring F) [IsLocalRing ↥N₀] (C' : Subring L) (hC'A : ∀ c : L, c ∈ C' → c ∈ A)
    (_hC'N : ∀ c : L, c ∈ C' → algebraMap L F c ∈ N₀)
    (hconst : ∀ g : ↥N₀, ∃ (o : ↥C') (h : algebraMap L F (o : L) ∈ N₀), ¬ IsUnit (g - ⟨_, h⟩))
    (T : Subring F) (hT : T = Subring.closure ((N₀ : Set F) ∪ Set.range (fun a : ↥A => algebraMap L
      F (a : L))))
    (𝔭 : Ideal ↥T)
    (h𝔭 : 𝔭 = Ideal.span ({t : ↥T | ∃ f : ↥N₀, ¬ IsUnit f ∧ (t : F) = (f : F)} ∪
      {t : ↥T | ∃ a : ↥A, a ∈ maximalIdeal ↥A ∧ (t : F) = algebraMap L F (a : L)}))
    (P : Place L F) (hP : P.IsRational) :
    ((∀ f : F, f ∈ N₀ → f ∈ P.toValuationSubring) ∧
      (∀ f : ↥N₀, ¬ IsUnit f → ∃ h : P.evalAt (f : F) ∈ A, (⟨P.evalAt (f : F), h⟩ : ↥A) ∈
        maximalIdeal ↥A)) ↔
    (∀ t : ↥T, (t : F) ∈ P.toValuationSubring ∧
        ∃ h : P.evalAt (t : F) ∈ A, (IsUnit (⟨P.evalAt (t : F), h⟩ : ↥A) ↔ t ∉ 𝔭)) :=
  Ws33.Core.core_two A N₀ C' hC'A hconst T hT 𝔭 h𝔭 P hP

theorem Ws33.Core.core_composed
    {L F : Type*} [Field L] [Field F] [Algebra L F] (A : ValuationSubring L)
    (N₀ : Subring F) [IsLocalRing ↥N₀] (C' : Subring L) (hC'A : ∀ c : L, c ∈ C' → c ∈ A)
    (hconst : ∀ g : ↥N₀, ∃ (o : ↥C') (h : algebraMap L F (o : L) ∈ N₀), ¬ IsUnit (g - ⟨_, h⟩))
    (T : Subring F) (hT : T = Subring.closure ((N₀ : Set F) ∪ Set.range (fun a : ↥A => algebraMap L
      F (a : L))))
    (𝔭 : Ideal ↥T)
    (h𝔭 : 𝔭 = Ideal.span ({t : ↥T | ∃ f : ↥N₀, ¬ IsUnit f ∧ (t : F) = (f : F)} ∪
      {t : ↥T | ∃ a : ↥A, a ∈ maximalIdeal ↥A ∧ (t : F) = algebraMap L F (a : L)}))
    (Lx : Subring F) (hLx : ∀ f : F, f ∈ Lx ↔ ∃ b c : ↥T, c ∉ 𝔭 ∧ f * (c : F) = (b : F))
    (P : Place L F) (hP : P.IsRational) :
    ((∀ f : F, f ∈ N₀ → f ∈ P.toValuationSubring) ∧
      (∀ f : ↥N₀, ¬ IsUnit f → ∃ h : P.evalAt (f : F) ∈ A, (⟨P.evalAt (f : F), h⟩ : ↥A) ∈
        maximalIdeal ↥A)) ↔
    (∀ f : F, f ∈ Lx → f ∈ P.toValuationSubring ∧
        ∃ h : P.evalAt f ∈ A, (IsUnit (⟨P.evalAt f, h⟩ : ↥A) ↔ ∃ g ∈ Lx, f * g = 1)) :=
  (Ws33.Core.core_two A N₀ C' hC'A hconst T hT 𝔭 h𝔭
      P hP).trans
    (Ws33.Core.core_one A T 𝔭 Lx hLx P hP)

theorem _root_.AlgebraicCurve.Place.forall_localSubring_iff_forall_localization
    {L F : Type*} [Field L] [Field F] [Algebra L F] (A : ValuationSubring L)
    (N₀ : Subring F) [IsLocalRing ↥N₀] (C' : Subring L) (hC'A : ∀ c : L, c ∈ C' → c ∈ A)
    (hconst : ∀ g : ↥N₀, ∃ (o : ↥C') (h : algebraMap L F (o : L) ∈ N₀), ¬ IsUnit (g - ⟨_, h⟩))
    (T : Subring F) (hT : T = Subring.closure ((N₀ : Set F) ∪ Set.range (fun a : ↥A => algebraMap L
      F (a : L))))
    (𝔭 : Ideal ↥T)
    (h𝔭 : 𝔭 = Ideal.span ({t : ↥T | ∃ f : ↥N₀, ¬ IsUnit f ∧ (t : F) = (f : F)} ∪
      {t : ↥T | ∃ a : ↥A, a ∈ maximalIdeal ↥A ∧ (t : F) = algebraMap L F (a : L)}))
    (Lx : Subring F) (hLx : ∀ f : F, f ∈ Lx ↔ ∃ b c : ↥T, c ∉ 𝔭 ∧ f * (c : F) = (b : F))
    (P : Place L F) (hP : P.IsRational) :
    ((∀ f : F, f ∈ N₀ → f ∈ P.toValuationSubring) ∧
      (∀ f : ↥N₀, ¬ IsUnit f → ∃ h : P.evalAt (f : F) ∈ A, (⟨P.evalAt (f : F), h⟩ : ↥A) ∈
        maximalIdeal ↥A)) ↔
    (∀ f : F, f ∈ Lx → f ∈ P.toValuationSubring ∧
        ∃ h : P.evalAt f ∈ A, (IsUnit (⟨P.evalAt f, h⟩ : ↥A) ↔ ∃ g ∈ Lx, f * g = 1)) :=
  Ws33.Core.core_composed A N₀ C' hC'A hconst T hT 𝔭 h𝔭 Lx hLx P hP
end AlgebraicCurves.Places.Proofs.Place_forall_localSubring_iff_forall_localization
