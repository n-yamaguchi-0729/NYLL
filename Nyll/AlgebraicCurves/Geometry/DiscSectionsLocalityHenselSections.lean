/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtEqSection

/-!
# Sections of a smooth disc

After localizing at a section, all prepared factors other than its parameter
are units. Each nonzero ideal contains a power of the parameter, so a least
such power generates it. The principal-kernel place theorem now applies.
The intersection assertion follows by cancelling one prepared factor at a
time using evaluation at its Hensel section.
-/

public section

open IsLocalRing

namespace AlgebraicCurve

private theorem noetherianParameter {R : Type} [CommRing R] (p : R)
    (step : ∀ x : R, IsUnit x ∨ p ∣ x)
    (bound : ∀ x : R, x ≠ 0 → ∃ n : ℕ, x ∣ p ^ n) : IsNoetherianRing R := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  by_cases zero : I = ⊥
  · rw [zero]; exact Submodule.fg_bot
  obtain ⟨x, hx, nz⟩ := (Submodule.ne_bot_iff I).mp zero
  obtain ⟨n, hn⟩ := bound x nz
  have powers : ∃ d : ℕ, p ^ d ∈ I := by
    obtain ⟨y, hy⟩ := hn
    exact ⟨n, by rw [hy]; exact I.mul_mem_right _ hx⟩
  let m := Nat.find powers
  have minimal : p ^ m ∈ I := Nat.find_spec powers
  have div (j : ℕ) (le : j ≤ m) (z : R) (hz : z ∈ I) : p ^ j ∣ z := by
    induction j with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ j ih =>
      obtain ⟨y, rfl⟩ := ih (Nat.le_of_succ_le le)
      rcases step y with u | ⟨b, rfl⟩
      · have hj : p ^ j ∈ I := (I.unit_mul_mem_iff_mem u).mp (by rwa [mul_comm])
        exact ((Nat.not_lt.mpr (Nat.find_min' powers hj)) le).elim
      · exact ⟨b, by rw [pow_succ, mul_assoc]⟩
  have eq : I = Ideal.span {p ^ m} := le_antisymm
    (fun z hz => Ideal.mem_span_singleton.mpr (div m le_rfl z hz))
    ((Ideal.span_singleton_le_iff_mem _).mpr minimal)
  rw [eq]
  exact Submodule.fg_span_singleton _

section

variable {L F : Type} [Field L] [Field F] [Algebra L F]
  {A : ValuationSubring L} {S : Subring F} {ι : ↥A →+* ↥S} {t : ↥S}

private theorem localNoetherian (hι : ∀ a : ↥A, (ι a : F) = algebraMap L F (a : L))
    (χ : ↥S →+* ↥A) (split : ∀ a, χ (ι a) = a)
    (kernel : RingHom.ker χ = Ideal.span {t - ι (χ t)})
    (normalized : ∀ z : F, z ≠ 0 → ∃ (c : L) (a b : ↥S),
      b ∉ (maximalIdeal ↥A).map ι ∧ (b : F) = z * (algebraMap L F c * a))
    (prepare : ∀ b : ↥S, b ∉ (maximalIdeal ↥A).map ι →
      ∃ (n : ℕ) (u : (↥S)ˣ) (r : Fin n → ↥A), (∀ i, r i ∈ maximalIdeal ↥A) ∧
        b = u.val * ∏ i, (t - ι (r i)))
    (O : Subring F) (mem : ∀ f : F, f ∈ O ↔
      ∃ a b : ↥S, b ∉ RingHom.ker χ ∧ f * (b : F) = (a : F)) : IsNoetherianRing O := by
  have incl (a : ↥S) : (a : F) ∈ O := (mem _).mpr
    ⟨a, 1, by rw [RingHom.mem_ker, map_one]; exact one_ne_zero, mul_one _⟩
  let i := S.subtype.codRestrict O incl
  have unit (a : ↥S) (ha : χ a ≠ 0) : IsUnit (i a) := by
    have nz : (a : F) ≠ 0 := fun e => ha ((congrArg χ (Subtype.ext e : a = 0)).trans (map_zero _))
    have inv : (a : F)⁻¹ ∈ O := (mem _).mpr ⟨1, a, ha, inv_mul_cancel₀ nz⟩
    exact IsUnit.of_mul_eq_one (b := ⟨_, inv⟩) (Subtype.ext (mul_inv_cancel₀ nz))
  have constants (c : L) : algebraMap L F c ∈ O := by
    obtain ⟨a, b, hb, eq⟩ := IsFractionRing.div_surjective A c
    have nz := mem_nonZeroDivisors_iff_ne_zero.mp hb
    refine (mem _).mpr ⟨ι a, ι b, by rw [RingHom.mem_ker, split]; exact nz, ?_⟩
    rw [hι, hι, ← map_mul, (eq_div_iff (show (b : L) ≠ 0 from
      fun e => nz (Subtype.ext e))).mp eq.symm]
    rfl
  let p := i (t - ι (χ t))
  apply noetherianParameter p
  · intro z
    obtain ⟨a, b, good, eq⟩ := (mem _).mp z.property
    have id : z * i b = i a := Subtype.ext eq
    by_cases ha : χ a = 0
    · right
      have div : p ∣ i a := by
        have key : a ∈ RingHom.ker χ := ha
        rw [kernel, Ideal.mem_span_singleton] at key
        exact map_dvd i key
      apply Ideal.mem_span_singleton.mp
      apply (Ideal.unit_mul_mem_iff_mem _ (unit b good)).mp
      rw [mul_comm, id]
      exact Ideal.mem_span_singleton.mpr div
    · exact Or.inl (isUnit_of_mul_isUnit_left (id.symm ▸ unit a ha))
  · intro z nz
    obtain ⟨c, a, b, good, eq⟩ := normalized z (fun e => nz (Subtype.ext e))
    have div : z ∣ i b :=
      ⟨⟨_, mul_mem (constants c) (incl a)⟩, Subtype.ext eq⟩
    obtain ⟨n, u, r, _, prep⟩ := prepare b good
    rw [prep, map_mul, map_prod] at div
    have fac (j : Fin n) : i (t - ι (r j)) ∣ p := by
      by_cases e : χ t = r j
      · rw [← e]
      · exact (isUnit_iff_dvd_one.mp (unit (t - ι (r j))
          (by rw [map_sub, split]; exact sub_ne_zero.mpr e))).trans (one_dvd _)
    have all : (∏ j, i (t - ι (r j))) ∣ ∏ _j : Fin n, p :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => fac j)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at all
    refine ⟨n, div.trans ?_⟩
    simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp (u.isUnit.map i)) all

private theorem residueSurjective (hι : ∀ a : ↥A, (ι a : F) = algebraMap L F (a : L))
    (χ : ↥S →+* ↥A) (split : ∀ a, χ (ι a) = a) (P : Place L F)
    (mem : ∀ f : F, f ∈ P.toValuationSubring ↔
      ∃ a b : ↥S, b ∉ RingHom.ker χ ∧ f * (b : F) = (a : F)) : P.IsRational := by
  let V := P.toValuationSubring
  have incl (a : ↥S) : (a : F) ∈ V := (mem _).mpr
    ⟨a, 1, by rw [RingHom.mem_ker, map_one]; exact one_ne_zero, mul_one _⟩
  let i := S.subtype.codRestrict V.toSubring incl
  have red (a : ↥S) : residue V (i a) = algebraMap L P.ResidueField (χ a : L) := by
    let d := a - ι (χ a)
    have kill : χ d = 0 := by unfold d; rw [map_sub, split, sub_self]
    have nonunit : (d : F) ∈ V.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff_or]
      by_cases nz : (d : F) = 0
      · exact Or.inl nz
      right
      intro h
      obtain ⟨g, b, good, eq⟩ := (mem _).mp h
      have e : b = d * g := Subtype.ext ((inv_mul_eq_iff_eq_mul₀ nz).mp eq)
      apply good
      rw [RingHom.mem_ker, e, map_mul, kill, zero_mul]
    have zero := (residue_eq_zero_iff _).mpr ((V.coe_mem_nonunits_iff
      (a := i d)).mp nonunit)
    have constant : i (ι (χ a)) = algebraMap L V (χ a : L) := Subtype.ext (hι _)
    unfold d at zero
    rw [map_sub, constant, map_sub, sub_eq_zero, ← ResidueField.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply L V P.ResidueField] at zero
    exact zero
  intro y
  obtain ⟨z, rfl⟩ := residue_surjective y
  obtain ⟨a, b, good, eq⟩ := (mem _).mp z.property
  have hz : z * i b = i a := Subtype.ext eq
  have nz : (χ b : L) ≠ 0 := fun e => good (Subtype.ext e)
  refine ⟨(χ a : L) / (χ b : L), ?_⟩
  rw [map_div₀, div_eq_iff ((map_ne_zero _).mpr nz), ← red, ← red, ← map_mul, hz]

end

theorem exists_disc_sections_locality_of_henselSections_of_weierstrassPreparation
    {L : Type} [Field L] (A : ValuationSubring L)
    {F : Type} [Field F] [Algebra L F]
    (S : Subring F) (_hS : IsLocalRing ↥S)
    (ι : ↥A →+* ↥S) (hι : ∀ a : ↥A, ((ι a : ↥S) : F) = algebraMap L F (a : L))
    (χ₀ : ↥S →+* ResidueField ↥A)
    (hχ₀C : ∀ a : ↥A, χ₀ (ι a) = IsLocalRing.residue ↥A a)
    (_hmax : ∀ f : ↥S, f ∈ maximalIdeal ↥S ↔ χ₀ f = 0)
    (t : ↥S)
    (hfrac : ∀ f : F, ∃ g h : ↥S, (h : F) ≠ 0 ∧ f * (h : F) = (g : F))
    (B : ValuationSubring F)
    (hunitB : ∀ f : ↥S, f ∉ (maximalIdeal ↥A).map ι → (f : F) ≠ 0 ∧ (f : F)⁻¹ ∈ B)
    (hB : ∀ f : F, f ∈ B → ∃ g h : ↥S, h ∉ (maximalIdeal ↥A).map ι ∧ f * (h : F) = (g : F))
    (_hprime : ((maximalIdeal ↥A).map ι).IsPrime) (htq : t ∉ (maximalIdeal ↥A).map ι)
    (he1 : ∀ f : F, f ≠ 0 → ∃ c : L, c ≠ 0 ∧ algebraMap L F c * f ∈ B ∧ (algebraMap L F c * f)⁻¹ ∈
      B)
    (hhensel : ∀ c : ↥A, IsLocalRing.residue ↥A c = 0 →
      ∃! χ : ↥S →+* ↥A, (∀ a : ↥A, χ (ι a) = a) ∧ (∀ f : ↥S, IsLocalRing.residue ↥A (χ f) = χ₀ f) ∧
        χ t = c)
    (hker : ∀ χ : ↥S →+* ↥A, (∀ a : ↥A, χ (ι a) = a) → (∀ f : ↥S, IsLocalRing.residue ↥A (χ f) = χ₀
      f) →
      RingHom.ker χ = Ideal.span {t - ι (χ t)})
    (hprep : ∀ h : ↥S, h ∉ (maximalIdeal ↥A).map ι →
      ∃ (n : ℕ) (u : (↥S)ˣ) (r : Fin n → ↥A), (∀ i, r i ∈ maximalIdeal ↥A) ∧
        h = (u : ↥S) * ∏ i, (t - ι (r i))) :
    ∃ D : Set (Place L F),
      (∀ P, P ∈ D ↔ (P.IsRational ∧ (∀ f : ↥S, (f : F) ∈ P.toValuationSubring ∧ P.evalAt (f : F) ∈
        A) ∧
        (∀ f : ↥S, A.valuation (P.evalAt (f : F)) < 1 ↔ χ₀ f = 0))) ∧
      (∀ χ : ↥S →+* ↥A, (∀ a : ↥A, χ (ι a) = a) → (∀ f : ↥S, IsLocalRing.residue ↥A (χ f) = χ₀ f) →
        ∃! P, P ∈ D ∧ ∀ f : ↥S, P.evalAt (f : F) = ((χ f : ↥A) : L)) ∧
      (∀ P ∈ D, ∀ f : F, f ∈ P.toValuationSubring ↔
        ∃ g h : ↥S, P.evalAt (h : F) ≠ 0 ∧ f * (h : F) = (g : F)) ∧
      (∀ f : F, f ≠ 0 → (∀ P ∈ D, P.ord f = 0) →
        ∃ (c : L) (u : (↥S)ˣ), c ≠ 0 ∧ algebraMap L F c * f = ((u : ↥S) : F)) ∧
      (∀ f : F, f ∈ B → (∀ P ∈ D, f ∈ P.toValuationSubring) → f ∈ S) := by
  classical
  let D : Set (Place L F) := {P | P.IsRational ∧
    (∀ f : ↥S, (f : F) ∈ P.toValuationSubring ∧ P.evalAt (f : F) ∈ A) ∧
    ∀ f : ↥S, A.valuation (P.evalAt (f : F)) < 1 ↔ χ₀ f = 0}
  let q := (maximalIdeal ↥A).map ι
  have nonzero (a : ↥A) (ha : a ∈ maximalIdeal ↥A) : ((t - ι a : ↥S) : F) ≠ 0 := by
    apply (hunitB _ ?_).1
    intro small
    apply htq
    simpa only [sub_add_cancel] using q.add_mem small (Ideal.mem_map_of_mem ι ha)
  have norm (z : F) (nz : z ≠ 0) :
      ∃ (c : L) (a b : ↥S), b ∉ q ∧ (b : F) = z * (algebraMap L F c * a) := by
    obtain ⟨c, hc, _, inv⟩ := he1 z nz
    obtain ⟨a, b, hb, eq⟩ := hB _ inv
    refine ⟨c, a, b, hb, ?_⟩
    rw [(inv_mul_eq_iff_eq_mul₀ (mul_ne_zero ((map_ne_zero _).mpr hc) nz)).mp eq]
    ring
  obtain ⟨χz, ⟨_, reduces, center⟩, _⟩ := hhensel 0 (map_zero _)
  have origin : χ₀ t = 0 := by rw [← reduces, center, map_zero]
  have constants (a : ↥A) : algebraMap L F (a : L) ∈ S := hι a ▸ (ι a).property
  have constEq (a : ↥A) : (⟨_, constants a⟩ : ↥S) = ι a := Subtype.ext (hι a).symm
  have realize (χ : ↥S →+* ↥A) (split : ∀ a, χ (ι a) = a)
      (red : ∀ f, residue A (χ f) = χ₀ f) :
      ∃ P ∈ D, (∀ f : ↥S, P.evalAt (f : F) = (χ f : L)) ∧
        ∀ x, x ∈ P.toValuationSubring ↔
          ∃ g h : ↥S, h ∉ RingHom.ker χ ∧ x * (h : F) = (g : F) := by
    have hc : χ t ∈ maximalIdeal ↥A := (residue_eq_zero_iff _).mp ((red t).trans origin)
    have neq : (t : F) ≠ algebraMap L F (χ t : L) := by
      rw [← hι, ← sub_ne_zero]
      exact nonzero _ hc
    obtain ⟨P, mem, eval, regular, _⟩ := exists_place_evalAt_eq_of_section_of_ker_eq_span
      A S constants hfrac t (χ t) neq χ (by intro a; rw [constEq, split]) rfl
      (by rw [constEq, hker χ split red])
      (localNoetherian hι χ split (hker χ split red) norm hprep)
    refine ⟨P, ⟨residueSurjective hι χ split P mem, ?_, ?_⟩, eval, mem⟩
    · intro f
      exact ⟨(regular f f.property).1, (eval f).symm ▸ (χ f).property⟩
    · intro f
      rw [eval, ← red, residue_eq_zero_iff]
      exact (ValuationSubring.valuation_lt_one_iff A (χ f)).symm
  have unique (χ : ↥S →+* ↥A) {P Q : Place L F}
      (mem : ∀ x, x ∈ P.toValuationSubring ↔
        ∃ g h : ↥S, h ∉ RingHom.ker χ ∧ x * (h : F) = (g : F))
      (hq : Q ∈ D) (value : ∀ h : ↥S, Q.evalAt (h : F) = (χ h : L)) : P = Q := by
    apply Place.eq_of_toValuationSubring_le
    intro x hx
    obtain ⟨g, h, good, eq⟩ := (mem _).mp hx
    have nz : (h : F) ≠ 0 := fun e => good (by rw [RingHom.mem_ker,
      show h = 0 from Subtype.ext e, map_zero])
    have ord := Q.ord_eq_zero_of_evalAt_ne_zero hq.1 (f := (h : F))
      (by rw [value]; exact fun e => good (Subtype.ext e))
    rw [show x = (g : F) / (h : F) from (eq_div_iff nz).mpr eq, div_eq_mul_inv]
    exact mul_mem (hq.2.1 g).1 (Q.integral_iff_order.mpr (by rw [Q.ord_inv, ord, neg_zero]))
  have regular : ∀ f : F, f ∈ B → (∀ P ∈ D, f ∈ P.toValuationSubring) → f ∈ S := by
    intro f hf safe
    let clears (b : ↥S) : Prop := ∀ z : F, (∀ P ∈ D, z ∈ P.toValuationSubring) →
      z * (b : F) ∈ S → z ∈ S
    have multiply {b d : ↥S} (hb : clears b) (hd : clears d) : clears (b * d) := by
      intro z hz h
      apply hb z hz
      apply hd _ (fun P hP => mul_mem (hz P hP) (hP.2.1 b).1)
      rw [mul_assoc]
      exact h
    have factor (a : ↥A) (ha : a ∈ maximalIdeal ↥A) : clears (t - ι a) := by
      obtain ⟨χ, ⟨split, red, atCenter⟩, _⟩ := hhensel a ((residue_eq_zero_iff _).mpr ha)
      obtain ⟨P, hd, ev, _⟩ := realize χ split red
      intro z hz integral
      let g : ↥S := ⟨_, integral⟩
      have van : χ g = 0 := by
        apply Subtype.ext
        rw [← ev]
        change P.evalAt (z * ((t - ι a : ↥S) : F)) = 0
        rw [P.evalAt_mul hd.1 (hz P hd) (hd.2.1 _).1, ev, map_sub, split,
          atCenter, sub_self, Subring.coe_zero, mul_zero]
      have ker : g ∈ RingHom.ker χ := van
      rw [hker χ split red, atCenter, Ideal.mem_span_singleton'] at ker
      obtain ⟨y, eq⟩ := ker
      have equal : (y : F) = z := mul_right_cancel₀ (nonzero a ha) (congrArg Subtype.val eq)
      exact equal ▸ y.property
    obtain ⟨g, b, good, eq⟩ := hB f hf
    obtain ⟨n, u, r, hr, form⟩ := hprep b good
    have up : clears u.val := by
      intro z _ h
      have inside := S.mul_mem h (u⁻¹).val.property
      rwa [mul_assoc, ← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Subring.coe_one, mul_one] at inside
    have product (s : Finset (Fin n)) : clears (∏ i ∈ s, (t - ι (r i))) := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact fun z _ hz => by rwa [Subring.coe_one, mul_one] at hz
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact multiply (factor _ (hr i)) ih
    exact multiply up (product Finset.univ) f safe (by rw [← form, eq]; exact g.property)
  refine ⟨D, fun _ => Iff.rfl, ?_, ?_, ?_, regular⟩
  · intro χ split red
    obtain ⟨P, hd, ev, mem⟩ := realize χ split red
    exact ⟨P, ⟨hd, ev⟩, fun Q h => (unique χ mem h.1 h.2).symm⟩
  · intro P hp f
    let j := S.subtype.codRestrict P.toValuationSubring.toSubring (fun x => (hp.2.1 x).1)
    let χ := ((P.regularEvaluation hp.1).comp j).codRestrict A.toSubring
      (fun x => (hp.2.1 x).2)
    have val (x : ↥S) : P.evalAt (x : F) = (χ x : L) := rfl
    have split (a : ↥A) : χ (ι a) = a := Subtype.ext (by rw [← val, hι, Place.evalAt_algebraMap])
    have red (x : ↥S) : residue A (χ x) = χ₀ x := by
      let y := x - ι (χ x)
      have small : χ y ∈ maximalIdeal ↥A := by
        unfold y
        rw [map_sub, split, sub_self]
        exact Ideal.zero_mem _
      have h := (hp.2.2 y).mp ((val y).symm ▸ (ValuationSubring.valuation_lt_one_iff A _).mp small)
      unfold y at h
      rw [map_sub, hχ₀C, sub_eq_zero] at h
      exact h.symm
    obtain ⟨Q, _, _, mem⟩ := realize χ split red
    have agree := unique χ mem hp val
    have desc := mem f
    rw [agree] at desc
    apply desc.trans
    have test (h : ↥S) : h ∉ RingHom.ker χ ↔ P.evalAt (h : F) ≠ 0 := by
      rw [RingHom.mem_ker, val]
      exact not_congr ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    simp only [test]
  · intro f nz orders
    obtain ⟨c, hc, hf, hi⟩ := he1 f nz
    let z := algebraMap L F c * f
    have hz : z ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr hc) nz
    have ord (P : Place L F) (hp : P ∈ D) : P.ord z = 0 := by
      unfold z
      rw [P.ord_mul ((map_ne_zero _).mpr hc) nz, P.ord_algebraMap, orders P hp, zero_add]
    let x : ↥S := ⟨z, regular _ hf fun P hp => P.integral_iff_order.mpr (ord P hp).ge⟩
    let y : ↥S := ⟨z⁻¹, regular _ hi fun P hp =>
      P.integral_iff_order.mpr (by rw [P.ord_inv, ord P hp, neg_zero])⟩
    exact ⟨c, ⟨x, y, Subtype.ext (mul_inv_cancel₀ hz), Subtype.ext (inv_mul_cancel₀ hz)⟩,
      hc, rfl⟩

end AlgebraicCurve
