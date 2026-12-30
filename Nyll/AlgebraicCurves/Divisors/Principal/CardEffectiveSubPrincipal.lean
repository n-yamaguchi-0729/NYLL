/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Principal.PrincipalHom
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-! # Enumerating sections by the fibres of the order map -/

@[expose] public section

namespace AlgebraicCurve

open Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]

private theorem proportional (constants : ConstantsAreBase K F) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (same : divOf (K := K) x = divOf y) :
    ∃ c : Kˣ, (c : K) • y = x := by
  let a := Additive.ofMul (Units.mk0 x hx)
  let b := Additive.ofMul (Units.mk0 y hy)
  have kernel : principalHom (K := K) (a - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr same
  obtain ⟨c, hc⟩ := (principalHom_eq_zero_iff constants _).mp kernel
  refine ⟨c, ?_⟩
  have ratio : algebraMap K F (c : K) = ((Units.mk0 x hx / Units.mk0 y hy : Fˣ) : F) :=
    congrArg Units.val hc
  rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0] at ratio
  rw [Algebra.smul_def, ratio, div_mul_cancel₀ _ hy]

private abbrev effectiveClass (C : Divisor K F) :=
  {D : Divisor K F // 0 ≤ D ∧ IsPrincipal (D - C)}

private theorem representative (C : Divisor K F) (D : effectiveClass C) :
    ∃ s : LSpace C, (s : F) ≠ 0 ∧ divOf (s : F) + C = D.val := by
  obtain ⟨f, hf, order⟩ := isPrincipal_iff_eq_divOf.mp D.property.2
  have inSpace : f ∈ LSpace C := by
    apply mem_lSpace_iff_ord.mpr
    right
    intro v
    rw [← divOf_coeff (K := K), ← order, sub_apply]
    have pos : 0 ≤ D.val v := D.property.1 v
    omega
  exact ⟨⟨f, inSpace⟩, hf, (sub_eq_iff_eq_add.mp order).symm⟩

private noncomputable def sectionEquiv (constants : ConstantsAreBase K F) (C : Divisor K F) :
    Option (Kˣ × effectiveClass C) ≃ LSpace C := by
  classical
  choose s nz order using representative C
  let encode : Option (Kˣ × effectiveClass C) → LSpace C :=
    fun o => o.elim 0 (fun t => (t.1 : K) • s t.2)
  have nonzero (a : Kˣ) (D : effectiveClass C) : encode (some (a, D)) ≠ 0 :=
    smul_ne_zero a.ne_zero (fun e => nz D (congrArg Subtype.val e))
  have image (a : Kˣ) (D : effectiveClass C) :
      divOf (encode (some (a, D)) : F) + C = D.val := by
    change divOf ((a : K) • (s D : F)) + C = D.val
    rw [divOf_smul_const a.ne_zero, order]
  apply Equiv.ofBijective encode
  constructor
  · rintro (_ | ⟨a, D⟩) (_ | ⟨b, E⟩) h
    · rfl
    · exact (nonzero b E h.symm).elim
    · exact (nonzero a D h).elim
    · have eq : D = E := Subtype.ext (by rw [← image a D, h, image])
      subst E
      have n : s D ≠ 0 := fun e => nz D (congrArg Subtype.val e)
      change (a : K) • s D = (b : K) • s D at h
      have eqUnit : a = b := Units.ext (smul_left_injective K n h)
      rw [eqUnit]
  · intro t
    by_cases zero : (t : F) = 0
    · exact ⟨none, Subtype.ext zero.symm⟩
    have eff : 0 ≤ divOf (t : F) + C := by
      intro v
      rw [zero_apply, add_apply, divOf_coeff]
      have bound := (mem_lSpace_iff_ord.mp t.property).resolve_left zero v
      omega
    let D : effectiveClass C := ⟨divOf (t : F) + C, eff, by
      rw [add_sub_cancel_right]
      exact mem_principal.mp (divOf_mem_principal zero)⟩
    have same : divOf (K := K) (t : F) = divOf (s D : F) := add_right_cancel (order D).symm
    obtain ⟨a, ha⟩ := proportional constants zero (nz D) same
    exact ⟨some (a, D), Subtype.ext ha⟩

theorem card_effective_sub_isPrincipal_of_finite
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    [IsCurveOver k F]
    (hC : ConstantsAreBase k F) (C : Divisor k F) :
    (Nat.card k - 1) *
        Nat.card {D : Divisor k F //
          0 ≤ D ∧ Divisor.IsPrincipal (D - C)} + 1 =
      Nat.card k ^ ell C := by
  classical
  have : FiniteDimensional k (LSpace (0 : Divisor k F)) := by
    rw [hC]
    infer_instance
  have : FiniteDimensional k (LSpace C) := finiteDimensional_lSpace C
  have : Finite (LSpace C) := Module.finite_of_finite k
  let e := sectionEquiv hC C
  have : Finite (Option (kˣ × effectiveClass C)) := Finite.of_injective _ e.injective
  have : Finite (kˣ × effectiveClass C) := Finite.of_injective some (fun _ _ h => Option.some.inj h)
  let : Fintype (kˣ × effectiveClass C) := Fintype.ofFinite _
  have count : Nat.card (Option (kˣ × effectiveClass C)) = Nat.card (kˣ × effectiveClass C) +
    1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]
  rw [Nat.card_prod, Nat.card_units] at count
  have size : Nat.card (LSpace C) = Nat.card k ^ ell C := Module.natCard_eq_pow_finrank
  exact count.symm.trans ((Nat.card_congr e).trans size)

end AlgebraicCurve
