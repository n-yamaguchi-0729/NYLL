/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Orders.UniqueValuationSubLtOne
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendental
public import Nyll.AlgebraicCurves.Places.Ramification.NcardAlgHomCompEqPreimageEqRamificationIndex
public import Nyll.AlgebraicCurves.Divisors.Correspondences.CorrespondenceFibers
public import Nyll.AlgebraicCurves.FunctionFields.Constants.FinrankAlongEqTraceEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.SeparableAlongCharZero
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Places.Degree.CardFiberAlongLeFinrankAlongIff
public import Nyll.AlgebraicCurves.Places.Evaluation.Value

/-! # Reduction of a correspondence on the two types of fibres -/

@[expose] public section

namespace AlgebraicCurve

namespace ConstantSpan

open scoped IntermediateField

/-- A single transcendental coordinate and a finite extension above it. -/
def Presented (k L : Type*) [Field k] [Field L] [Algebra k L] : Prop :=
  ∃ t : L, Transcendental k t ∧ FiniteDimensional k⟮t⟯ L

variable {K F E FE F' F'E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE]
    [Field F'] [Algebra K F'] [Field F'E] [Algebra E F'E] [Algebra F' F'E]

theorem Presented.finiteType (h : Presented K F) : Algebra.EssFiniteType K F := by
  obtain ⟨_, _, d⟩ := h
  exact essFiniteType_of_finiteDimensional_adjoin_simple d

theorem Presented.curve [CharZero K] (h : Presented K F) : IsCurveOver K F := by
  obtain ⟨t, ht, d⟩ := h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact isCurveOver_of_transcendental ht d (Algebra.IsSeparable.of_integral _ _)

theorem Presented.extend (h : Presented K F) {i : F →ₐ[K] F'} (finite : FiniteAlong K i) :
    Presented K F' := by
  obtain ⟨t, ht, d⟩ := h
  exact ⟨i t, fg_of_finiteAlong i finite ht d⟩

theorem Presented.finite (h : Presented K F) (target : Presented K F') (i : F →ₐ[K] F') :
    FiniteAlong K i := by
  obtain ⟨t, ht, _⟩ := h
  exact finiteAlong_of_functionField i ht target

/-- The place evaluates each element of the original field by the given embedding. -/
def Centre (P : Place E FE) (e : F →ₐ[K] E) : Prop :=
  ∀ f : F, P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE (e f)) < 1

theorem Centre.value {P : Place E FE} {e : F →ₐ[K] E} (c : Centre P e) (f : F) :
    P.HasValue (algebraMap F FE f) (e f) :=
  (P.hasValue_iff_vanishesAt_sub _ _).mpr
    (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      (P.toValuationSubring.mem_nonunits_iff.mpr (c f)))

theorem Centre.unique {P : Place E FE} {a b : F →ₐ[K] E}
    (c : Centre P a) (d : Centre P b) : a = b :=
  AlgHom.ext fun t => (c.value t).unique (d.value t)

theorem Centre.restrict {W : Place E F'E} {σ : F' →ₐ[K] E} (c : Centre W σ)
    (i : F →ₐ[K] F') (j : FE →ₐ[E] F'E) (hj : j.toRingHom.IsIntegral)
    (comm : ∀ f, j (algebraMap F FE f) = algebraMap F' F'E (i f)) :
    Centre (W.restrictAlong j hj) (σ.comp i) := by
  intro f
  apply (W.restrictAlong j hj).toValuationSubring.mem_nonunits_iff.mp
  change _ ∈ (W.toValuationSubring.comap j.toRingHom).nonunits
  rw [ValuationSubring.mem_nonunits_comap_iff]
  change j (algebraMap F FE f - algebraMap E FE (σ (i f))) ∈ W.toValuationSubring.nonunits
  rw [map_sub, comm, AlgHom.commutes]
  exact W.toValuationSubring.mem_nonunits_iff.mpr (c (i f))

theorem inertia_one [IsAlgClosed K] [IsCurveOver K F']
    (i : F →ₐ[K] F') (hi : i.toRingHom.IsIntegral) (w : Place K F') :
    w.inertiaDegAlong i hi = 1 := by
  let : Algebra F F' := algebraAlong i
  have := isScalarTower_along i
  have := isIntegral_along i hi
  exact w.inertiaDeg_eq_one_of_deg_eq_one (IsCurveOver.deg_eq_one_of_isAlgClosed w)

theorem expansion [IsAlgClosed K] [IsCurveOver K F']
    (i j : F →ₐ[K] F') (hi : i.toRingHom.IsIntegral) (hj : j.toRingHom.IsIntegral)
    (P : Place K F) (n : ℤ) :
    Divisor.correspondence i j hi hj (Finsupp.single P n) =
      ∑ w ∈ Place.fiberAlong i hi P,
        Finsupp.single (w.restrictAlong j hj) (n * w.ramificationIndexAlong i) := by
  simp only [Divisor.correspondence_single, inertia_one, Nat.cast_one, mul_one]

private theorem extensions [CharZero K] [IsAlgClosed E] (i : F →ₐ[K] F')
    (finite : FiniteAlong K i) (e : F →ₐ[K] E) :
    ∃ S : Finset (F' →ₐ[K] E), (∀ f, f ∈ S ↔ f.comp i = e) ∧ S.card = finrankAlong K i := by
  classical
  let : Algebra F F' := algebraAlong i
  let : Algebra F E := algebraAlong e
  have := isScalarTower_along i
  have := isScalarTower_along e
  have : FiniteDimensional F F' := finite
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F F' := Algebra.IsSeparable.of_integral F F'
  let includeMap : (F' →ₐ[F] E) ↪ (F' →ₐ[K] E) :=
    ⟨fun σ => σ.restrictScalars K, AlgHom.restrictScalars_injective K⟩
  refine ⟨Finset.univ.map includeMap, ?_, ?_⟩
  · intro σ
    rw [Finset.mem_map]
    constructor
    · rintro ⟨g, _, rfl⟩
      exact AlgHom.ext (fun f => g.commutes f)
    · intro h
      let g : F' →ₐ[F] E := { σ.toRingHom with commutes' := fun x => AlgHom.congr_fun h x }
      exact ⟨g, Finset.mem_univ _, AlgHom.ext fun _ => rfl⟩
  · rw [Finset.card_map, Finset.card_univ]
    exact AlgHom.card F F' E

variable [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra K F'E] [IsScalarTower K E F'E] [IsScalarTower K F' F'E]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    [IsCurveOver K F] [IsCurveOver K F'] [IsCurveOver E FE] [IsCurveOver E F'E]

open Classical in
/-- A geometric fibre is the set of extensions of the given embedding.
Its size already reaches the rank, so all its ramification indices are one. -/
theorem geometric (f : Presented K F) (u : Presented E FE)
    (gu : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (g : Presented K F') (v : Presented E F'E)
    (gv : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (i : F →ₐ[K] F') (hi : i.toRingHom.IsIntegral)
    (j : FE →ₐ[E] F'E) (hj : j.toRingHom.IsIntegral)
    (comm : ∀ a, j (algebraMap F FE a) = algebraMap F' F'E (i a))
    {P : Place E FE} {e : F →ₐ[K] E} (h : Centre P e) :
    ∃ (S : Finset (F' →ₐ[K] E)) (lift : (F' →ₐ[K] E) → Place E F'E),
      (∀ σ, σ ∈ S ↔ σ.comp i = e) ∧ Function.Injective lift ∧
      (∀ σ, Centre (lift σ) σ) ∧ S.image lift = Place.fiberAlong j hj P ∧
      ∀ W ∈ Place.fiberAlong j hj P, W.ramificationIndexAlong j = 1 := by
  obtain ⟨fi, fj, rank, _⟩ :=
    finrankAlong_eq_and_trace_eq_of_constantFieldExtension_of_isAlgClosed
      K F f F' g i hi E FE u gu F'E v gv j comm hj
  have : Algebra.EssFiniteType E FE := u.finiteType
  have : Algebra.EssFiniteType E F'E := v.finiteType
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap K FE).injective
  obtain ⟨bound, criterion⟩ := Place.card_fiberAlong_le_finrankAlong_and_iff
    j hj fj (separableAlong_of_charZero j hj) P
  obtain ⟨S, mem, size⟩ := extensions i fi e
  choose lift centres using fun σ =>
    ((Place.existsUnique_valuation_sub_lt_one_of_constantFieldExtension
    K F' g E F'E v gv).1 σ).exists
  have point (σ) : Centre (lift σ) σ := centres σ
  have inj : Function.Injective lift := by
    intro a b eq
    have tmp := point a
    rw [eq] at tmp
    exact tmp.unique (point b)
  have sub : S.image lift ⊆ Place.fiberAlong j hj P := by
    intro W hw
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hw
    apply Place.mem_fiberAlong.mpr
    have atP := (point σ).restrict i j hj comm
    rw [(mem σ).mp hσ] at atP
    exact Place.eq_of_forall_valuation_sub_lt_one_of_constantFieldExtension
      K F f E FE u gu e _ P atP h
  have count : (S.image lift).card = finrankAlong E j :=
    (Finset.card_image_of_injective S inj).trans (size.trans rank.symm)
  have eq := Finset.eq_of_subset_of_card_le sub (bound.trans_eq count.symm)
  exact ⟨S, lift, mem, inj, point, eq, criterion.mp (eq ▸ count)⟩

end ConstantSpan
namespace ConstantSpan

variable {K F E FE F' F'E : Type*} [Field K] [Field F] [Algebra K F]
    [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE]
    [Field F'] [Algebra K F'] [Field F'E] [Algebra E F'E] [Algebra F' F'E]

/-- Integrality at the reduced place is detected by values in the valuation subring. -/
def Reduction (A : ValuationSubring E) (r : Place E FE → Place K F) : Prop :=
  ∀ (P : Place E FE) (f : F), f ∈ (r P).toValuationSubring ↔
    ∃ a : E, a ∈ A ∧ P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE a) < 1

variable {A : ValuationSubring E} {r : Place E FE → Place K F}

theorem Reduction.atCentre (red : Reduction A r) {P : Place E FE} {e : F →ₐ[K] E}
    (h : Centre P e) (t : F) : t ∈ (r P).toValuationSubring ↔ e t ∈ A := by
  rw [red]
  refine ⟨?_, fun a => ⟨e t, a, h t⟩⟩
  rintro ⟨b, hb, near⟩
  have hv : P.HasValue (algebraMap F FE t) b :=
    (P.hasValue_iff_vanishesAt_sub _ _).mpr
      (ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
        (P.toValuationSubring.mem_nonunits_iff.mpr near))
  rwa [(h.value t).unique hv]

omit [Algebra K E] in
theorem Reduction.le (red : Reduction A r) (P : Place E FE) :
    (r P).toValuationSubring ≤ P.toValuationSubring.comap (algebraMap F FE) := by
  intro t ht
  obtain ⟨a, _, ha⟩ := (red P t).mp ht
  have d := (P.toValuationSubring.valuation_le_one_iff _).mp ha.le
  change algebraMap F FE t ∈ P.toValuationSubring
  simpa only [sub_add_cancel] using add_mem d (P.algebraMap_mem' a)

private theorem placeOfEmbedding (g : Presented K F') (A : ValuationSubring E)
    (constants : ∀ a : K, algebraMap K E a ∈ A)
    (rational : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (σ : F' →ₐ[K] E) :
    ∃ q : Place K F', ∀ t, t ∈ q.toValuationSubring ↔ σ t ∈ A := by
  obtain ⟨x, tx, dim⟩ := g
  let B := A.comap σ.toRingHom
  have base (k : K) : algebraMap K F' k ∈ B := by
    change σ (algebraMap K F' k) ∈ A
    rw [σ.commutes]
    exact constants k
  have proper : B ≠ ⊤ := by
    intro whole
    have inside (t : F') : σ t ∈ A := show t ∈ B from whole.symm ▸ ValuationSubring.mem_top t
    let m : F' →+* A := σ.toRingHom.codRestrict A.toSubring inside
    obtain ⟨k, small⟩ := rational _ (inside x)
    have nz : x - algebraMap K F' k ≠ 0 :=
      sub_ne_zero.mpr fun h => tx (h.symm ▸ isAlgebraic_algebraMap k)
    have one := (A.valuation_eq_one_iff _).mp ((IsUnit.mk0 _ nz).map m)
    change A.valuation (σ (x - algebraMap K F' k)) = 1 at one
    rw [map_sub, σ.commutes] at one
    exact small.ne one
  obtain ⟨q, eq⟩ := Place.exists_of_valuationSubring_of_finiteDimensional x B base proper
  exact ⟨q, fun t => show t ∈ q.toValuationSubring ↔ t ∈ B by rw [eq]⟩

omit [Algebra K E] in
private theorem restrict_comap (i : F →ₐ[K] F') (hi : i.toRingHom.IsIntegral)
    (j : FE →ₐ[E] F'E) (hj : j.toRingHom.IsIntegral)
    (comm : ∀ t, j (algebraMap F FE t) = algebraMap F' F'E (i t))
    {W : Place E F'E} {q : Place K F'}
    (above : W.toValuationSubring.comap (algebraMap F' F'E) = q.toValuationSubring) :
    (W.restrictAlong j hj).toValuationSubring.comap (algebraMap F FE) =
      (q.restrictAlong i hi).toValuationSubring := by
  refine SetLike.ext fun t => ?_
  change j (algebraMap F FE t) ∈ W.toValuationSubring ↔ i t ∈ q.toValuationSubring
  rw [comm, ← above, ValuationSubring.mem_comap]

variable [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra K F'E] [IsScalarTower K E F'E] [IsScalarTower K F' F'E]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    [IsCurveOver K F] [IsCurveOver K F'] [IsCurveOver E FE] [IsCurveOver E F'E]
    (f : Presented K F) (u : Presented E FE)
    (gu : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (g : Presented K F') (v : Presented E F'E)
    (gv : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (i j : F →ₐ[K] F') (hi : i.toRingHom.IsIntegral) (hj : j.toRingHom.IsIntegral)
    (a b : FE →ₐ[E] F'E) (ha : a.toRingHom.IsIntegral) (hb : b.toRingHom.IsIntegral)
    (left : ∀ t, a (algebraMap F FE t) = algebraMap F' F'E (i t))
    (right : ∀ t, b (algebraMap F FE t) = algebraMap F' F'E (j t))

include f u gu g v gv left right in
private theorem single (red : Reduction A r) (constants : ∀ t : K, algebraMap K E t ∈ A)
    (rational : ∀ t : E, t ∈ A → ∃ k : K, A.valuation (t - algebraMap K E k) < 1)
    (P : Place E FE) (n : ℤ) :
    Finsupp.mapDomain r (Divisor.correspondence a b ha hb (Finsupp.single P n)) =
      Divisor.correspondence i j hi hj (Finsupp.mapDomain r (Finsupp.single P n)) := by
  classical
  rw [expansion, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, expansion]
  simp only [Finsupp.mapDomain_single]
  by_cases regular : ∀ t : F, algebraMap F FE t ∈ P.toValuationSubring
  · obtain ⟨e, he⟩ := (Place.existsUnique_valuation_sub_lt_one_of_constantFieldExtension
      K F f E FE u gu).2 P regular
    have h : Centre P e := he
    obtain ⟨S, l, mem, inj, centres, image, simple⟩ := geometric f u gu g v gv i hi a ha left h
    choose q eval using placeOfEmbedding g A constants rational
    have restrict (σ : F' →ₐ[K] E) (hσ : σ ∈ S) :
        (q σ).restrictAlong i hi = r P := by
      apply Place.ext
      refine SetLike.ext fun t => ?_
      change i t ∈ (q σ).toValuationSubring ↔ _
      rw [eval, red.atCentre h, ← AlgHom.comp_apply, (mem σ).mp hσ]
    have maps : ∀ σ ∈ S, q σ ∈ Place.fiberAlong i hi (r P) :=
      fun σ hσ => Place.mem_fiberAlong.mpr (restrict σ hσ)
    have reindex (σ : F' →ₐ[K] E) :
        r ((l σ).restrictAlong b hb) = (q σ).restrictAlong j hj := by
      apply Place.ext
      refine SetLike.ext fun t => ?_
      change _ ↔ j t ∈ (q σ).toValuationSubring
      rw [red.atCentre ((centres σ).restrict j b hb right), eval, AlgHom.comp_apply]
    rw [← image, Finset.sum_image inj.injOn, ← Finset.sum_fiberwise_of_maps_to maps]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    let T := S.filter (fun σ => q σ = Q)
    have count : T.card = Q.ramificationIndexAlong i := by
      rw [← Place.ncard_algHom_comp_eq_preimage_eq_ramificationIndexAlong
        K F F' f i hi (f.finite g i) E A e (r P) (red.atCentre h) Q (Place.mem_fiberAlong.mp hQ),
        ← Set.ncard_coe_finset]
      apply congrArg Set.ncard
      ext σ
      rw [Finset.mem_coe, Finset.mem_filter, mem, Set.mem_ofPred_eq]
      apply and_congr_right
      intro _
      constructor
      · rintro rfl
        exact eval σ
      · intro z
        exact Place.ext (SetLike.ext fun t => (eval σ t).trans (z t).symm)
    have point (σ) (m : σ ∈ T) :
        Finsupp.single (r ((l σ).restrictAlong b hb))
            (n * ((l σ).ramificationIndexAlong a : ℤ)) =
          Finsupp.single (Q.restrictAlong j hj) n := by
      obtain ⟨hs, eq⟩ := Finset.mem_filter.mp m
      have inF : l σ ∈ Place.fiberAlong a ha P := image ▸ Finset.mem_image_of_mem l hs
      rw [simple _ inF, Nat.cast_one, mul_one, reindex, eq]
    rw [Finset.sum_congr (rfl : T = T) point, Finset.sum_const, count, Finsupp.smul_single,
      nsmul_eq_mul, mul_comm]
  · have proper : P.toValuationSubring.comap (algebraMap F FE) ≠ ⊤ := by
      intro eq
      apply regular
      intro t
      exact show t ∈ P.toValuationSubring.comap (algebraMap F FE) from
        eq.symm ▸ ValuationSubring.mem_top t
    have base := (ValuationSubring.eq_of_le_of_ne_top _ (red.le P) proper).symm
    obtain ⟨Z, _, orders, unique⟩ := Place.exists_comap_algebraMap_eq_of_constantFieldExtension
      K F E FE f u gu (r P)
    have zp := unique P base
    subst Z
    choose l rings val onlyLift using
      Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F' E F'E g v gv
    have above (q) (hq : q ∈ Place.fiberAlong i hi (r P)) :
        (l q).restrictAlong a ha = P := by
      apply unique
      rw [restrict_comap i hi a ha left (rings q), Place.mem_fiberAlong.mp hq]
    symm
    refine Finset.sum_bij (fun q _ => l q) (fun q hq => Place.mem_fiberAlong.mpr (above q hq))
      ?_ ?_ ?_
    · intro q _ z _ eq
      exact Place.ext ((rings q).symm.trans ((congrArg (fun W : Place E F'E =>
        W.toValuationSubring.comap (algebraMap F' F'E)) eq).trans (rings z)))
    · intro W hW
      have wp := Place.mem_fiberAlong.mp hW
      have bad : W.toValuationSubring.comap (algebraMap F' F'E) ≠ ⊤ := by
        intro eq
        apply regular
        intro t
        rw [← wp]
        change a (algebraMap F FE t) ∈ W.toValuationSubring
        rw [left]
        exact show i t ∈ W.toValuationSubring.comap (algebraMap F' F'E) from
          eq.symm ▸ ValuationSubring.mem_top (i t)
      obtain ⟨q, eq⟩ := Place.exists_toValuationSubring_eq_comap_of_ne_top
        (K := K) (algebraMap F' F'E) W (fun c => by
          rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K E F'E]
          exact W.algebraMap_mem' _) bad
      refine ⟨q, Place.mem_fiberAlong.mpr (Place.ext ?_), (onlyLift q W eq.symm).symm⟩
      rw [← restrict_comap i hi a ha left eq.symm, wp, base]
    · intro q hq
      have proj : r ((l q).restrictAlong b hb) = q.restrictAlong j hj :=
        Place.eq_of_toValuationSubring_le
          ((red.le _).trans_eq (restrict_comap j hj b hb right (rings q)))
      obtain ⟨t, unit⟩ := (r P).exists_ord_eq_one
      have wt := val q (i t)
      rw [← left, Place.ord_restrictAlong a ha, above q hq, orders, Place.ord_restrictAlong i hi,
        Place.mem_fiberAlong.mp hq, unit, mul_one, mul_one] at wt
      rw [proj, wt]

end ConstantSpan

open ConstantSpan in
theorem Divisor.mapDomain_placeReduction_correspondence
    (K F : Type*) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K] [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    (F' : Type*) [Field F'] [Algebra K F'] [HasPrincipalDivisors K F']
    (φ ψ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfin : FiniteAlong K ψ) (_hN : NormFormulaAlong K ψ hfin)
    (E FE : Type*) [Field E] [Field FE] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE] [IsAlgClosed E] [IsCurveOver E FE]
    (hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (F'E : Type*) [Field F'E] [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E]
    [IsScalarTower K E F'E] [IsScalarTower K F' F'E] [IsCurveOver E F'E]
    (hfgE' : ∃ x' : F'E, Transcendental E x' ∧
      FiniteDimensional (IntermediateField.adjoin E ({x'} : Set F'E)) F'E)
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φE ψE : FE →ₐ[E] F'E)
    (hφcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (hψcomm : ∀ f : F, ψE (algebraMap F FE f) = algebraMap F' F'E (ψ f))
    (hφE : φE.toRingHom.IsIntegral) (hψE : ψE.toRingHom.IsIntegral)
    (_hFIE : FundamentalIdentityAlong E φE hφE)
    (hfinE : FiniteAlong E ψE) (_hNE : NormFormulaAlong E ψE hfinE)
    (A : ValuationSubring E) (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (r : Place E FE → Place K F)
    (hr : ∀ (P : Place E FE) (f : F), f ∈ (r P).toValuationSubring ↔
      ∃ a : E, a ∈ A ∧ P.toValuationSubring.valuation (algebraMap F FE f - algebraMap E FE a) < 1)
    (D : Divisor E FE) :
    Finsupp.mapDomain r (Divisor.correspondence φE ψE hφE hψE D) =
      Divisor.correspondence φ ψ hφ hψ (Finsupp.mapDomain r D) := by
  have f : Presented K F := hfg
  have g := f.extend hfin
  have : IsCurveOver K F' := g.curve
  have red : Reduction A r := hr
  induction D using Finsupp.induction with
  | zero => simp only [map_zero, Finsupp.mapDomain_zero]
  | single_add P n d _ _ ih =>
    simp only [map_add, Finsupp.mapDomain_add, ih]
    exact congrArg (· + Divisor.correspondence φ ψ hφ hψ (Finsupp.mapDomain r d))
      (ConstantSpan.single f hfgE hgen g hfgE' hgen' φ ψ hφ hψ φE ψE
      hφE hψE hφcomm hψcomm red hKA hArat P n)

end AlgebraicCurve
