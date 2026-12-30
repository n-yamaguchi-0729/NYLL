/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Units.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Star.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Nyll.JannsenWingberg.FiniteAlgebra.PerfectPairingDivisibility
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Finite power correction of a self-adjoint unit

For a finite nilpotent left ideal `I`, the units congruent to `1` form a group of
order `Nat.card I`. If `2` is a unit, this order is odd, giving the power correction
in Corollary `cor:finite-adjoint-correction` of `padic_AbsoluteGalois_Simplification.tex`.
-/

@[expose] public section

namespace ProCGroups.FiniteAlgebra

variable {A : Type*} [Ring A]

private theorem isNilpotent_of_mem_ideal_pow_eq_bot (I : Ideal A) {n : ℕ}
    (hI : I ^ n = ⊥) {x : A} (hx : x ∈ I) : IsNilpotent x := by
  have hp : x ^ n ∈ I ^ n := Ideal.pow_mem_pow hx n
  rw [hI] at hp
  exact ⟨n, (Submodule.mem_bot (R := A)).mp hp⟩

private theorem isUnit_of_sub_one_mem (I : Ideal A) {n : ℕ} (hI : I ^ n = ⊥)
    {x : A} (hx : x - 1 ∈ I) : IsUnit x := by
  simpa only [sub_add_cancel] using (isNilpotent_of_mem_ideal_pow_eq_bot I hI hx).isUnit_add_one

/-- An element congruent to a unit modulo a nilpotent left ideal is a unit. -/
theorem isUnit_of_sub_mem_of_ideal_pow_eq_zero (I : Ideal A) {n : ℕ} (hI : I ^ n = ⊥)
    {a b : A} (hb : IsUnit b) (hab : a - b ∈ I) : IsUnit a := by
  let u : Aˣ := hb.unit
  have hScaled : (↑u⁻¹ : A) * a - 1 ∈ I := by
    have h := I.mul_mem_left (↑u⁻¹ : A) hab
    rw [mul_sub, u.inv_mul_of_eq hb.unit_spec] at h
    exact h
  have hUnit := u.isUnit.mul (isUnit_of_sub_one_mem I hI hScaled)
  simpa only [Units.mul_inv_cancel_left] using hUnit

private def principalUnits (I : Ideal A) : Subgroup Aˣ where
  carrier := {u | (u : A) - 1 ∈ I}
  one_mem' := by
    change (1 : A) - 1 ∈ I
    rw [sub_self]
    exact I.zero_mem
  mul_mem' := by
    intro a b ha hb
    change (a : A) - 1 ∈ I at ha
    change (b : A) - 1 ∈ I at hb
    change (a : A) * (b : A) - 1 ∈ I
    have h := I.add_mem (I.mul_mem_left (a : A) hb) ha
    rwa [mul_sub, mul_one, sub_add_sub_cancel] at h
  inv_mem' := by
    intro a ha
    change (a : A) - 1 ∈ I at ha
    change (↑a⁻¹ : A) - 1 ∈ I
    have h := I.neg_mem (I.mul_mem_left (↑a⁻¹ : A) ha)
    rwa [mul_sub, a.inv_mul, mul_one, neg_sub] at h

private noncomputable def principalUnitsEquiv (I : Ideal A) {n : ℕ} (hI : I ^ n = ⊥) :
    principalUnits I ≃ I := by
  let u (x : I) : IsUnit ((x : A) + 1) :=
    (isNilpotent_of_mem_ideal_pow_eq_bot I hI x.property).isUnit_add_one
  refine
    { toFun := fun a => ⟨(a.val : A) - 1, a.property⟩
      invFun := fun x => ⟨(u x).unit, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change (↑(u x).unit : A) - 1 ∈ I
    rw [(u x).unit_spec, add_sub_cancel_right]
    exact x.property
  · intro a
    apply Subtype.ext
    apply Units.ext
    change (↑(u ⟨(a.val : A) - 1, a.property⟩).unit : A) = (a.val : A)
    rw [IsUnit.unit_spec, sub_add_cancel]
  · intro x
    apply Subtype.ext
    change (↑(u x).unit : A) - 1 = (x : A)
    rw [IsUnit.unit_spec, add_sub_cancel_right]

private theorem odd_card_ideal (I : Ideal A) [Finite I] (hTwo : IsUnit (2 : A)) :
    Odd (Nat.card I) := by
  by_contra hOdd
  have hDvd : 2 ∣ Nat.card I := (Nat.not_odd_iff_even.mp hOdd).two_dvd
  let primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := I) 2 hDvd
  have hTwoSMul : (2 : ℕ) • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  have hTwoMul : (2 : A) * (x : A) = 0 := by
    have h := congrArg (fun a : I => (a : A)) hTwoSMul
    change (2 : ℕ) • (x : A) = 0 at h
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using h
  have hZero : x = 0 := Subtype.ext (hTwo.mul_left_cancel (hTwoMul.trans (mul_zero _).symm))
  rw [hZero, addOrderOf_zero] at hx
  omega

/-- The original finite principal-unit argument gives the correcting power
before any adjoint operation is chosen. -/
theorem finite_power_correction (I : Ideal A) [Finite I]
    (hTwo : IsUnit (2 : A)) {n : ℕ} (hI : I ^ n = ⊥) {c : A}
    (hc : c - 1 ∈ I) :
    let u := c ^ ((Nat.card I - 1) / 2)
    Odd (Nat.card I) ∧ IsUnit u ∧ u - 1 ∈ I ∧ Commute u c ∧ u * c * u = 1 := by
  let hUnit : IsUnit c := isUnit_of_sub_one_mem I hI hc
  let cU : principalUnits I := ⟨hUnit.unit, by
    change (↑hUnit.unit : A) - 1 ∈ I
    rw [hUnit.unit_spec]
    exact hc⟩
  have hCPow : c ^ Nat.card I = 1 := by
    have h : cU ^ Nat.card I = 1 := by
      rw [← Nat.card_congr (principalUnitsEquiv I hI)]
      exact pow_card_eq_one'
    have hVal := congrArg (fun a : principalUnits I => (a.val : A)) h
    change (↑(hUnit.unit ^ Nat.card I) : A) = 1 at hVal
    rwa [Units.val_pow_eq_pow_val, hUnit.unit_spec] at hVal
  let k := (Nat.card I - 1) / 2
  have hMem : c ^ k - 1 ∈ I := by
    have h := (cU ^ k).property
    change (↑(hUnit.unit ^ k) : A) - 1 ∈ I at h
    rwa [Units.val_pow_eq_pow_val, hUnit.unit_spec] at h
  have hOdd := odd_card_ideal I hTwo
  have hExp : k + 1 + k = Nat.card I := by
    obtain ⟨m, hm⟩ := odd_iff_exists_bit1.mp hOdd
    dsimp only [k]
    omega
  refine ⟨hOdd, hUnit.pow k, hMem, Commute.pow_self c k, ?_⟩
  change c ^ k * c * c ^ k = 1
  rw [← pow_succ, ← pow_add, hExp, hCPow]

/-- The explicit finite power corrects a self-adjoint unit congruent to `1` modulo `I`. -/
theorem finite_adjoint_correction [StarRing A] (I : Ideal A) [Finite I]
    (hTwo : IsUnit (2 : A)) {n : ℕ} (hI : I ^ n = ⊥) {c : A}
    (hc : c - 1 ∈ I) (hStar : star c = c) :
    let u := c ^ ((Nat.card I - 1) / 2)
    Odd (Nat.card I) ∧ IsUnit u ∧ u - 1 ∈ I ∧ star u = u ∧ Commute u c ∧ u * c * u = 1 := by
  obtain ⟨hOdd, hUnit, hMem, hComm, hCorrect⟩ := finite_power_correction I hTwo hI hc
  refine ⟨hOdd, hUnit, hMem, ?_, hComm, hCorrect⟩
  rw [star_pow, hStar]

/-- Congruent alternating forms on the same finite projective module are
matched by the existing finite power correction. The correction commutes with
the original group action, preserves the reduction, and fixes every vector
whose pairing functional was already matched. The second form need not be
assumed perfect. -/
theorem exists_equivariant_isometry_of_nilpotent_pairing_difference
    {R : Type*} {M : Type*} {G : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [Finite M]
    [Module.Projective R M] [Group G]
    (r : R) (hr : IsNilpotent r) (hTwo : IsUnit (2 : R))
    (ρ : G →* M ≃ₗ[R] M) (η : G →* Rˣ)
    (B : M ≃ₗ[R] Module.Dual R M) (C : M →ₗ[R] Module.Dual R M)
    (hBAlt : B.toLinearMap.IsAlt) (hCAlt : C.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : R) * B x y)
    (hCAction : ∀ g x y, C (ρ g x) (ρ g y) = (η g : R) * C x y)
    (hReduction : ∀ x y, C x y - B x y ∈ Ideal.span {r}) :
    ∃ U : M ≃ₗ[R] M,
      (∀ g x, U (ρ g x) = ρ g (U x)) ∧
      (∀ x y, C (U x) (U y) = B x y) ∧
      (∀ x, C x = B x → U x = x) ∧
      ∀ x, ∃ y : M, r • y = U x - x := by
  classical
  let A₀ := Module.End R M
  let c : A₀ := B.symm.toLinearMap.comp C
  let a : R →+* A₀ := algebraMap R A₀
  let I : Ideal A₀ := Ideal.span {a r}
  let : Finite A₀ := Finite.of_injective (fun f : A₀ => (f : M → M)) DFunLike.coe_injective
  let : Finite I := Finite.of_injective Subtype.val Subtype.coe_injective
  let : I.IsTwoSided := ⟨by
    intro x y hx
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨z * y, ?_⟩
    calc
      (z * y) * a r = z * (y * a r) := mul_assoc _ _ _
      _ = z * (a r * y) := congrArg (z * ·) (Algebra.commutes r y).symm
      _ = z * a r * y := (mul_assoc _ _ _).symm⟩
  obtain ⟨N, hN⟩ := hr
  have hI : I ^ N = ⊥ := by
    change (Ideal.span {a r}) ^ N = ⊥
    rw [Ideal.span_singleton_pow, ← map_pow, hN, map_zero, Ideal.span_singleton_zero]
  have hCompare (x y : M) : B (c x) y = C x y := by
    change B (B.symm (C x)) y = C x y
    rw [B.apply_symm_apply]
  let d : A₀ := c - 1
  have hDiv (x : M) : ∃ y : M, r • y = d x := by
    apply (exists_smul_eq_iff_pairing_mem_span B r (d x)).mpr
    intro y
    change B (c x - x) y ∈ Ideal.span {r}
    rw [map_sub]
    change B (c x) y - B x y ∈ Ideal.span {r}
    rw [hCompare]
    exact hReduction x y
  let m : M →ₗ[R] M := r • LinearMap.id
  let f : M →ₗ[R] LinearMap.range m := d.codRestrict _ (fun x => by
    obtain ⟨y, hy⟩ := hDiv x
    exact ⟨y, hy⟩)
  obtain ⟨D, hD⟩ :=
    Module.projective_lifting_property m.rangeRestrict f m.surjective_rangeRestrict
  have hc : c - 1 ∈ I := by
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨D, ?_⟩
    ext x
    have h := congrArg Subtype.val (DFunLike.congr_fun hD x)
    change r • D x = d x at h
    change D (r • x) = d x
    rw [map_smul]
    exact h
  have hTwoA : IsUnit (2 : A₀) := by
    simpa only [map_ofNat] using hTwo.map a
  obtain ⟨_, hUnit, hMem, _, hCorrect⟩ := finite_power_correction I hTwoA hI hc
  let k := (Nat.card I - 1) / 2
  let u : A₀ := c ^ k
  let U : M ≃ₗ[R] M := LinearMap.GeneralLinearGroup.generalLinearEquiv R M hUnit.unit
  have hU (x : M) : U x = u x := by
    change (hUnit.unit : A₀) x = u x
    rw [hUnit.unit_spec]
  have hAdj (x y : M) : B (c x) y = B x (c y) := by
    have hSkewB := hBAlt.neg (c y) x
    change -B (c y) x = B x (c y) at hSkewB
    rw [hCompare] at hSkewB
    exact (hCompare x y).trans ((hCAlt.neg y x).symm.trans hSkewB)
  have hAdjPow (j : ℕ) : ∀ x y : M, B ((c ^ j) x) y = B x ((c ^ j) y) := by
    induction j with
    | zero => intro x y; rfl
    | succ j ih =>
      intro x y
      calc
        B ((c ^ (j + 1)) x) y = B (c ((c ^ j) x)) y := by rw [pow_succ']; rfl
        _ = B ((c ^ j) x) (c y) := hAdj _ _
        _ = B x ((c ^ j) (c y)) := ih _ _
        _ = B x ((c ^ (j + 1)) y) := by rw [pow_succ]; rfl
  have hcAction (g : G) (x : M) : c (ρ g x) = ρ g (c x) := by
    apply B.injective
    ext y
    obtain ⟨z, rfl⟩ := (ρ g).surjective y
    rw [hCompare, hCAction, hBAction, hCompare]
  have hPowAction (j : ℕ) (g : G) (x : M) :
      (c ^ j) (ρ g x) = ρ g ((c ^ j) x) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ']
      change c ((c ^ j) (ρ g x)) = ρ g (c ((c ^ j) x))
      rw [ih, hcAction]
  refine ⟨U, fun g x => ?_, fun x y => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [hU, hU]
    exact hPowAction k g x
  · rw [hU, hU, ← hCompare]
    rw [← hAdjPow k]
    have h := congrArg (fun v : A₀ => v x) hCorrect
    change u (c (u x)) = x at h
    change B (u (c (u x))) y = B x y
    rw [h]
  · have hcx : c x = x := by
      apply B.injective
      change B (B.symm (C x)) = B x
      rw [B.apply_symm_apply, hx]
    have hPowFix (j : ℕ) : (c ^ j) x = x := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ']
        change c ((c ^ j) x) = x
        rw [ih, hcx]
    exact (hU x).trans (hPowFix k)
  · obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hMem
    refine ⟨v x, ?_⟩
    have h := congrArg (fun f : A₀ => f x) hv
    change v (r • x) = u x - x at h
    rw [map_smul] at h
    exact h.trans (congrArg (· - x) (hU x).symm)

private theorem exists_prime_multiple_of_reduction_eq_zero
    (p s : ℕ) [Fact p.Prime] (hs : 0 < s) (z : ZMod (p ^ s))
    (hz : ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) z = 0) :
    ∃ a : ZMod (p ^ s), (p : ZMod (p ^ s)) * a = z := by
  let : NeZero (p ^ s) := ⟨pow_ne_zero s (Fact.out : p.Prime).ne_zero⟩
  let R := ZMod (p ^ s)
  let red : R →+* ZMod p := ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)
  have hCast : red z = (z.val : ZMod p) :=
    (congrArg red (ZMod.natCast_zmod_val z).symm).trans (map_natCast red z.val)
  have hz' : (z.val : ZMod p) = 0 := hCast.symm.trans hz
  obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff z.val p).mp hz'
  refine ⟨(a : R), ?_⟩
  calc
    (p : R) * (a : R) = ((p * a : ℕ) : R) := (Nat.cast_mul p a).symm
    _ = (z.val : R) := congrArg (Nat.cast : ℕ → R) ha.symm
    _ = z := ZMod.natCast_zmod_val z

/-- Equality after the original coefficient reduction modulo the odd prime
is enough for the same finite-power correction over `ZMod (p ^ s)`. Its
congruence to the identity and its already matched vectors are retained. -/
theorem exists_equivariant_isometry_of_primePower_reduction
    (p s : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {M : Type*} {G : Type*} [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [Finite M] [Module.Projective (ZMod (p ^ s)) M] [Group G]
    (ρ : G →* M ≃ₗ[ZMod (p ^ s)] M) (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (C : M →ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (hBAlt : B.toLinearMap.IsAlt) (hCAlt : C.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (hCAction : ∀ g x y, C (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * C x y)
    (hReduction : ∀ x y,
      ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (C x y) =
        ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p) (B x y)) :
    ∃ U : M ≃ₗ[ZMod (p ^ s)] M,
      (∀ g x, U (ρ g x) = ρ g (U x)) ∧
      (∀ x y, C (U x) (U y) = B x y) ∧
      (∀ x, C x = B x → U x = x) ∧
      ∀ x, ∃ y : M, (p : ZMod (p ^ s)) • y = U x - x := by
  let R := ZMod (p ^ s)
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hnil : IsNilpotent (p : R) := by
    refine ⟨s, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hTwo : IsUnit (2 : R) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mpr
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact hp.ne_one h
    · exact hp2 h
  apply exists_equivariant_isometry_of_nilpotent_pairing_difference
    (p : R) hnil hTwo ρ η B C hBAlt hCAlt hBAction hCAction
  intro x y
  let red : R →+* ZMod p := ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)
  let z : R := C x y - B x y
  have hz : red z = 0 := by
    change red (C x y - B x y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (hReduction x y)
  obtain ⟨a, ha⟩ := exists_prime_multiple_of_reduction_eq_zero p s hs z hz
  exact Ideal.mem_span_singleton'.mpr ⟨a, (mul_comm a (p : R)).trans ha⟩

/-- A lift of a residual skew endomorphism gives an exact equivariant
isometry of the original form with the prescribed next congruence. The
finite-power correction changes `1 + p^(i+1) A` only by `p^(i+2)`. -/
theorem exists_equivariant_isometry_of_residual_skew_endomorphism
    (p s i : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hs : 0 < s)
    {M : Type*} {G : Type*} [AddCommGroup M] [Module (ZMod (p ^ s)) M]
    [Finite M] [Module.Projective (ZMod (p ^ s)) M] [Group G]
    (ρ : G →* M ≃ₗ[ZMod (p ^ s)] M) (η : G →* (ZMod (p ^ s))ˣ)
    (B : M ≃ₗ[ZMod (p ^ s)] Module.Dual (ZMod (p ^ s)) M)
    (hBAlt : B.toLinearMap.IsAlt)
    (hBAction : ∀ g x y, B (ρ g x) (ρ g y) = (η g : ZMod (p ^ s)) * B x y)
    (A : Module.End (ZMod (p ^ s)) M)
    (hAAction : ∀ g x, A (ρ g x) = ρ g (A x))
    (hSkew : ∀ x y, ZMod.castHom (dvd_pow_self p hs.ne') (ZMod p)
      (B (A x) y + B x (A y)) = 0) :
    ∃ U : M ≃ₗ[ZMod (p ^ s)] M,
      (∀ g x, U (ρ g x) = ρ g (U x)) ∧
      (∀ x y, B (U x) (U y) = B x y) ∧
      ∀ x, ∃ z : M, (p : ZMod (p ^ s)) ^ (i + 2) • z =
        U x - (x + (p : ZMod (p ^ s)) ^ (i + 1) • A x) := by
  let R := ZMod (p ^ s)
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let t : R := (p : R) ^ (i + 1)
  let r : R := (p : R) ^ (i + 2)
  have hnil : IsNilpotent (p : R) := by
    refine ⟨s, ?_⟩
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hnilT : IsNilpotent t := IsNilpotent.pow_succ i hnil
  have hnilR : IsNilpotent r := IsNilpotent.pow_succ (i + 1) hnil
  have hnilA : IsNilpotent (t • A) := by
    obtain ⟨N, hN⟩ := hnilT
    refine ⟨N, ?_⟩
    rw [smul_pow, hN, zero_smul]
  have hUnit : IsUnit (1 + t • A) := hnilA.isUnit_one_add
  let L : M ≃ₗ[R] M := LinearMap.GeneralLinearGroup.generalLinearEquiv R M hUnit.unit
  have hL (x : M) : L x = x + t • A x := by
    change (hUnit.unit : Module.End R M) x = x + t • A x
    rw [hUnit.unit_spec]
    rfl
  have hLAction (g : G) (x : M) : L (ρ g x) = ρ g (L x) := by
    simp only [hL, hAAction, map_add, map_smul]
  let C : M →ₗ[R] Module.Dual R M :=
    L.toLinearMap.dualMap.comp (B.toLinearMap.comp L.toLinearMap)
  have hC (x y : M) : C x y = B (L x) (L y) := rfl
  have hCAlt : C.IsAlt := by
    intro x
    exact hBAlt.self_eq_zero (L x)
  have hCAction (g : G) (x y : M) : C (ρ g x) (ρ g y) = (η g : R) * C x y := by
    rw [hC, hC, hLAction, hLAction, hBAction]
  have hExpansion (x y : M) : C x y - B x y =
      t * (B (A x) y + B x (A y)) + t * t * B (A x) (A y) := by
    rw [hC]
    simp only [hL, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    ring
  have htp : t * (p : R) = r := (pow_succ (p : R) (i + 1)).symm
  have htt : t * t = r * (p : R) ^ i := by
    change (p : R) ^ (i + 1) * (p : R) ^ (i + 1) =
      (p : R) ^ (i + 2) * (p : R) ^ i
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hReduction (x y : M) : C x y - B x y ∈ Ideal.span {r} := by
    obtain ⟨d, hd⟩ := exists_prime_multiple_of_reduction_eq_zero p s hs
      (B (A x) y + B x (A y)) (hSkew x y)
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨d + (p : R) ^ i * B (A x) (A y), ?_⟩
    rw [hExpansion, ← hd]
    calc
      (d + (p : R) ^ i * B (A x) (A y)) * r =
          r * d + (r * (p : R) ^ i) * B (A x) (A y) := by ring
      _ = (t * (p : R)) * d + (t * t) * B (A x) (A y) := by rw [htp, htt]
      _ = t * ((p : R) * d) + t * t * B (A x) (A y) := by ring
  have hTwo : IsUnit (2 : R) := by
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hs).mpr
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with h | h
    · exact hp.ne_one h
    · exact hp2 h
  obtain ⟨V, hVAction, hVForm, _, hVDiv⟩ :=
    exists_equivariant_isometry_of_nilpotent_pairing_difference r hnilR hTwo
      ρ η B C hBAlt hCAlt hBAction hCAction hReduction
  refine ⟨V.trans L, ?_, ?_, ?_⟩
  · intro g x
    change L (V (ρ g x)) = ρ g (L (V x))
    rw [hVAction, hLAction]
  · intro x y
    exact hVForm x y
  · intro x
    obtain ⟨z, hz⟩ := hVDiv x
    refine ⟨L z, ?_⟩
    change r • L z = L (V x) - (x + t • A x)
    calc
      r • L z = L (r • z) := (map_smul L r z).symm
      _ = L (V x - x) := congrArg L hz
      _ = L (V x) - L x := map_sub L (V x) x
      _ = L (V x) - (x + t • A x) := congrArg (fun a => L (V x) - a) (hL x)

end ProCGroups.FiniteAlgebra
