/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.TameFrobenius
public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Enlarging only the Frobenius period in a finite tame quotient -/

public section

noncomputable section

namespace JannsenWingberg.TamePresentation

open ClassFormation ProCGroups

variable {D : Type*} [Group D] [TopologicalSpace D]

/-- Reduce the actual unramified degree modulo the indicated positive period. -/
@[expose] def degreeReduction (q n : ℕ) (hn : 0 < n) :
    Carrier q →ₜ* Multiplicative (ZMod n) :=
  (⟨(zHatReduction n hn).toAddMonoidHom.toMultiplicative,
    (zHatReduction n hn).continuous_toFun⟩ : ZHatMul →ₜ* Multiplicative (ZMod n)).comp (degree q)

/-- Record the given tame quotient and the unramified degree with the longer period. -/
@[expose] def degreeCoverComparison {q n : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n) :
    Carrier q →ₜ* (D × Multiplicative (ZMod n)) := κ.prod (degreeReduction q n hn)

/-- The finite tame cover is the image with both the old quotient and the longer degree. -/
abbrev DegreeCover {q n : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n) :=
  (degreeCoverComparison κ hn).toMonoidHom.range

/-- The tame presentation maps onto its degree cover. -/
@[expose] def degreeCoverMap {q n : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n) :
    Carrier q →ₜ* DegreeCover κ hn :=
  ProCGroups.ContinuousMonoidHom.rangeRestrict (degreeCoverComparison κ hn)

/-- Every element of the finite degree cover has an original tame representative. -/
theorem degreeCoverMap_surjective {q n : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n) :
    Function.Surjective (degreeCoverMap κ hn) :=
  (degreeCoverComparison κ hn).toMonoidHom.rangeRestrict_surjective

/-- Forget the extended degree and return to the original tame quotient. -/
@[expose] def degreeCoverProjection {q n : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n) :
    DegreeCover κ hn →ₜ* D :=
  (ContinuousMonoidHom.fst D (Multiplicative (ZMod n))).comp
    (ProCGroups.ContinuousMonoidHom.subtype (DegreeCover κ hn))

/-- Projection of the degree cover preserves the given tame quotient. -/
theorem degreeCoverProjection_comp {q n : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n) :
    (degreeCoverProjection κ hn).comp (degreeCoverMap κ hn) = κ := rfl

/-- Enlarging only the unramified degree adds no power to the inertia period. -/
theorem degreeCoverMap_tau_pow_eq_one {q n e : ℕ} (κ : Carrier q →ₜ* D) (hn : 0 < n)
    (hτ : κ (tau q) ^ e = 1) : degreeCoverMap κ hn (tau q) ^ e = 1 := by
  apply Subtype.ext
  apply Prod.ext hτ
  change ((degreeReduction q n hn) (tau q)) ^ e = 1
  have h : degreeReduction q n hn (tau q) = 1 := by
    apply Multiplicative.toAdd.injective
    change zHatReduction n hn (degree q (tau q)).toAdd = 0
    rw [degree_tau]
    exact map_zero (zHatReduction n hn)
  rw [h, one_pow]

/-- If degree on the old kernel lies in `fℤ̂`, the degree cover modulo `f*n`
has cyclic kernel of order `n`, with generator the actual Frobenius `f`-th power. -/
theorem exists_degreeCover_kernel_equiv {q f n : ℕ} (κ : Carrier q →ₜ* D)
    (hf : 0 < f) (hn : 0 < n)
    (hσ : κ (sigma q) ^ f = 1)
    (hDegree : ∀ t, κ t = 1 → ∃ v : ZHat, zHatMulNat f v = (degree q t).toAdd) :
    let η := degreeCoverMap κ (Nat.mul_pos hf hn)
    let C := (degreeCoverProjection κ (Nat.mul_pos hf hn)).toMonoidHom.ker
    ∃ (a : C) (e : Multiplicative (ZMod n) ≃* C),
      a.val = η (sigma q) ^ f ∧ e (Multiplicative.ofAdd 1) = a := by
  let hfn := Nat.mul_pos hf hn
  let S := DegreeCover κ hfn
  let η := degreeCoverMap κ hfn
  let C := (degreeCoverProjection κ hfn).toMonoidHom.ker
  let r : C →* Multiplicative (ZMod (f * n)) :=
    (MonoidHom.snd D (Multiplicative (ZMod (f * n)))).comp (S.subtype.comp C.subtype)
  have hInject : Function.Injective r := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (x.property.trans y.property.symm) h
  let a : C := ⟨η (sigma q) ^ f, by
    change degreeCoverProjection κ hfn (η (sigma q) ^ f) = 1
    rw [map_pow]
    exact hσ⟩
  have hSecond : r a = Multiplicative.ofAdd (f : ZMod (f * n)) := by
    change (degreeReduction q (f * n) hfn (sigma q)) ^ f = _
    have h : degreeReduction q (f * n) hfn (sigma q) = Multiplicative.ofAdd 1 := by
      apply Multiplicative.toAdd.injective
      change zHatReduction (f * n) hfn (degree q (sigma q)).toAdd = 1
      rw [degree_sigma]
      exact zHatReduction_one (f * n) hfn
    rw [h, ← ofAdd_nsmul, nsmul_one]
  have hGen (x : C) : x ∈ Subgroup.zpowers a := by
    obtain ⟨t, ht⟩ := (degreeCoverComparison κ hfn).toMonoidHom.rangeRestrict_surjective x.val
    change η t = x.val at ht
    have htK : κ t = 1 := (congrArg (degreeCoverProjection κ hfn) ht).trans x.property
    obtain ⟨v, hv⟩ := hDegree t htK
    let d := (zHatReduction (f * n) hfn).toAddMonoidHom
    have hvalue : (r x).toAdd = f • d v := by
      have he : (r x).toAdd = d (degree q t).toAdd :=
        congrArg (fun z : S => z.val.2.toAdd) ht.symm
      rw [he, ← hv]
      exact map_nsmul d f v
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (d v)
    refine ⟨k, hInject ?_⟩
    rw [map_zpow, hSecond]
    apply Multiplicative.toAdd.injective
    change k • (f : ZMod (f * n)) = (r x).toAdd
    rw [hvalue, ← hk, zsmul_eq_mul, nsmul_eq_mul]
    exact mul_comm _ _
  have hOrder (k : ℕ) : a ^ k = 1 ↔ n ∣ k := by
    have hForm : r (a ^ k) = Multiplicative.ofAdd ((f * k : ℕ) : ZMod (f * n)) := by
      rw [map_pow, hSecond, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_mul]
      exact congrArg Multiplicative.ofAdd (mul_comm _ _)
    constructor
    · intro h
      have hzero := congrArg Multiplicative.toAdd ((hForm.symm.trans (congrArg r h)).trans
        (map_one r))
      exact Nat.dvd_of_mul_dvd_mul_left hf ((ZMod.natCast_eq_zero_iff (f * k) (f * n)).mp hzero)
    · intro h
      apply hInject
      rw [hForm, map_one]
      exact congrArg Multiplicative.ofAdd
        ((ZMod.natCast_eq_zero_iff (f * k) (f * n)).mpr (Nat.mul_dvd_mul_left f h))
  have ha : orderOf a = n := Nat.dvd_antisymm
    (orderOf_dvd_iff_pow_eq_one.mpr ((hOrder n).2 dvd_rfl))
    ((hOrder (orderOf a)).1 (pow_orderOf_eq_one a))
  have hc : Nat.card C = n := (orderOf_eq_card_of_forall_mem_zpowers hGen).symm.trans ha
  let e := zmodMulEquivOfGenerator hGen hc
  exact ⟨a, e, rfl, zmodMulEquivOfGenerator_apply_ofAdd_one hGen hc⟩

end JannsenWingberg.TamePresentation
