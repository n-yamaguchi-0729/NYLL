/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.Wilson
public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierCoordinates
public import Nyll.AlgebraicCurves.Differentials.Kaehler.DerivationAddMulLeftPowChar
public import Nyll.AlgebraicCurves.Differentials.Logarithmic.Logarithmic

/-! # Cartier fixed points via the p-curvature of a rank one connection

In the frame dt write a form as g dt. The equation for a horizontal section
is δf = gf. The p-th power of this connection is multiplication by the
difference between the p-th powers of the Cartier coordinate and g.
-/

public section

namespace AlgebraicCurve.CartierLogarithmic

open Cartier PthPower KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP F ℓ]

private theorem extract (δ : Derivation K F F) {t : F} (ht : δ t = 1) (a : Fin ℓ → F) :
    (δ.toLinearMap ^ (ℓ - 1)) (∑ i, a i ^ ℓ * t ^ i.val) =
      -(a ⟨ℓ - 1, Nat.sub_lt hℓ.out.pos Nat.one_pos⟩ ^ ℓ) := by
  let j : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ.out.pos Nat.one_pos⟩
  have term (i : Fin ℓ) (k : ℕ) :
      (δ.toLinearMap ^ k) (a i ^ ℓ * t ^ i.val) =
        i.val.descFactorial k • (a i ^ ℓ * t ^ (i.val - k)) := by
    induction k with
    | zero => rw [pow_zero, one_apply_eq_self, Nat.descFactorial_zero, one_smul, Nat.sub_zero]
    | succ k ih =>
      rw [pow_succ']
      change δ ((δ.toLinearMap ^ k) _) = _
      rw [ih, map_nsmul, Derivation.leibniz, Derivation.map_pow_char_eq_zero δ ℓ,
        smul_zero, add_zero, Derivation.leibniz_pow, ht, smul_eq_mul (t ^ _), mul_one,
        smul_comm (a i ^ ℓ), smul_eq_mul, smul_smul, Nat.descFactorial_succ,
        Nat.mul_comm, Nat.sub_sub]
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · have wilson : ((ℓ - 1).factorial : F) = -1 := by
      simpa only [map_natCast, map_neg, map_one] using
        congrArg (ZMod.castHom (dvd_refl ℓ) F) (ZMod.wilsons_lemma (p := ℓ))
    rw [term, show j.val = ℓ - 1 from rfl, Nat.descFactorial_self, Nat.sub_self, pow_zero,
      mul_one, ← Nat.cast_smul_eq_nsmul F, wilson, neg_one_smul]
  · intro i _ ne
    have h : i.val ≠ ℓ - 1 := fun eq => ne (Fin.ext eq)
    have lt : i.val < ℓ - 1 := by have := i.isLt; omega
    rw [term, Nat.descFactorial_eq_zero_iff_lt.mpr lt, zero_smul]

section Frame

variable {t : F} (e : F ≃ₗ[F] Ω[F⁄K]) (unit : e 1 = D K F t)
    (C : Ω[F⁄K] → Ω[F⁄K])
    (digits : ∀ g : F, ∃ a : Fin ℓ → F, g = ∑ i, a i ^ ℓ * t ^ i.val ∧
      C (e g) = e (a ⟨ℓ - 1, Nat.sub_lt hℓ.out.pos Nat.one_pos⟩))

include unit digits in
private theorem iterate_formula :
    let δ := e.symm.toLinearMap.compDer (D K F)
    δ.toLinearMap ^ ℓ = 0 ∧ ∀ g : F,
      (δ.toLinearMap ^ (ℓ - 1)) g = -(e.symm (C (e g)) ^ ℓ) := by
  let δ := e.symm.toLinearMap.compDer (D K F)
  have ht : δ t = 1 := e.symm_apply_eq.mpr unit.symm
  have formula (g : F) : (δ.toLinearMap ^ (ℓ - 1)) g = -(e.symm (C (e g)) ^ ℓ) := by
    obtain ⟨a, rfl, ha⟩ := digits g
    rw [ha, e.symm_apply_apply, extract δ ht]
  refine ⟨?_, formula⟩
  have split := Nat.sub_add_cancel (show 1 ≤ ℓ from hℓ.out.pos)
  change δ.toLinearMap ^ ℓ = 0
  rw [← split, pow_succ']
  apply LinearMap.ext
  intro g
  change δ ((δ.toLinearMap ^ (ℓ - 1)) g) = 0
  rw [formula, map_neg, Derivation.map_pow_char_eq_zero δ ℓ, neg_zero]

include unit digits in
theorem fixed_iff_horizontal (ω : Ω[F⁄K]) :
    C ω = ω ↔ ∃ f : F, f ≠ 0 ∧ ω = dlog K f := by
  let δ := e.symm.toLinearMap.compDer (D K F)
  let g := e.symm ω
  let T := δ.toLinearMap + LinearMap.mulLeft K (-g)
  have horizontal (f : F) (hf : f ≠ 0) : T f = 0 ↔ ω = dlog K f := by
    change δ f + -g * f = 0 ↔ ω = f⁻¹ • D K F f
    rw [neg_mul, ← sub_eq_add_neg, sub_eq_zero, ← e.symm.injective.eq_iff,
      map_smul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hf, mul_comm g, eq_comm]
    rfl
  obtain ⟨nil, last⟩ := iterate_formula e unit C digits
  have curvature : T ^ ℓ = LinearMap.mulLeft K (e.symm (C ω) ^ ℓ - g ^ ℓ) := by
    change (δ.toLinearMap + LinearMap.mulLeft K (-g)) ^ ℓ = _
    have form : e g = ω := e.apply_symm_apply ω
    rw [Derivation.add_mulLeft_pow_char ℓ, nil, zero_add, map_neg, last, form,
      neg_neg, show (-g) ^ ℓ = -(g ^ ℓ) from map_neg (frobenius F ℓ) g,
      add_comm, sub_eq_add_neg]
  constructor
  · intro fixed
    rw [fixed, show e.symm ω = g from rfl, sub_self, LinearMap.mulLeft_zero_eq_zero] at curvature
    by_contra! noSolution
    have inj : Function.Injective T := by
      apply LinearMap.ker_eq_bot.mp
      exact LinearMap.ker_eq_bot'.mpr fun f h => by
        by_contra hf
        exact noSolution f hf ((horizontal f hf).mp h)
    apply one_ne_zero (α := F)
    apply inj.iterate ℓ
    rw [← pow_apply_eq_iterate T, ← pow_apply_eq_iterate T, curvature,
      LinearMap.zero_apply, LinearMap.zero_apply]
  · rintro ⟨f, hf, eq⟩
    have vanished : (T ^ ℓ) f = 0 := by
      rw [← Nat.sub_add_cancel (show 1 ≤ ℓ from hℓ.out.pos), pow_succ]
      change (T ^ (ℓ - 1)) (T f) = 0
      rw [(horizontal f hf).mpr eq, map_zero]
    rw [curvature] at vanished
    change (e.symm (C ω) ^ ℓ - g ^ ℓ) * f = 0 at vanished
    exact e.symm.injective (frobenius_inj F ℓ (sub_eq_zero.mp
      ((mul_eq_zero.mp vanished).resolve_right hf)))

end Frame

section Constructed

variable (t : F) (hdt : D K F t ≠ 0) (hspan : Submodule.span F {D K F t} = ⊤)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)

private theorem expansion (g : F) :
    ∃ a : Fin ℓ → F, g = ∑ i, a i ^ ℓ * t ^ i.val ∧
      cartier t hdt hspan hsep hdeg (differentialFrame t hdt hspan g) =
        differentialFrame t hdt hspan (a ⟨ℓ - 1, Nat.sub_lt hℓ.out.pos Nat.one_pos⟩) := by
  refine ⟨fun i => pthRoot (powerCoefficients t hsep hdeg g i), ?_, ?_⟩
  · simp only [pthRoot_pow]
    exact powerCoefficients_spec t hsep hdeg g
  · rw [cartier, differentialCoordinate, LinearEquiv.symm_apply_apply]
    rfl

theorem cartier_exact (f : F) : cartier t hdt hspan hsep hdeg (D K F f) = 0 := by
  let e := differentialFrame t hdt hspan
  obtain ⟨nil, last⟩ := iterate_formula e (t := t) (by exact one_smul F (D K F t))
    _ (expansion t hdt hspan hsep hdeg)
  let δ := e.symm.toLinearMap.compDer (D K F)
  have h : (δ.toLinearMap ^ (ℓ - 1)) (δ f) = 0 := by
    change (δ.toLinearMap ^ (ℓ - 1) * δ.toLinearMap) f = 0
    rw [← pow_succ, Nat.sub_add_cancel hℓ.out.pos, nil, LinearMap.zero_apply]
  have form : e (δ f) = D K F f := e.apply_symm_apply _
  rw [last, form, neg_eq_zero, pow_eq_zero_iff hℓ.out.ne_zero] at h
  exact e.symm.injective (h.trans (map_zero e.symm).symm)

end Constructed

theorem cartier_dlog (t : F)
    (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)
    {f : F} (hf : f ≠ 0) :
    cartier (K := K) t hdt hspan hsep hdeg (dlog K f)
      = dlog K f := by
  exact (fixed_iff_horizontal (differentialFrame t hdt hspan) (t := t)
    (by exact one_smul F (D K F t))
    _ (expansion t hdt hspan hsep hdeg) _).mpr ⟨f, hf, rfl⟩

end AlgebraicCurve.CartierLogarithmic
