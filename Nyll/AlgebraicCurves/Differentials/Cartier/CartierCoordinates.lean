/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.RingTheory.Derivation.MapPowChar
public import Nyll.AlgebraicCurves.Differentials.Cartier.PthPowerKernel
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
import Mathlib.FieldTheory.KummerPolynomial

/-! # Three coordinate isomorphisms for the Cartier operator

Write a differential in the chosen frame, expand its coefficient over
the Frobenius image, and invert Frobenius on the last component.
-/

@[expose] public section

noncomputable section

namespace AlgebraicCurve.Cartier

open Polynomial IntermediateField PthPower KaehlerDifferential Module

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] [CharP F ℓ]

omit hℓ in
theorem D_pow_char (g : F) :
    KaehlerDifferential.D K F (g ^ ℓ) = 0 := Derivation.map_pow_char_eq_zero (D K F) ℓ g

theorem not_mem_pthPowers_of_D_ne_zero {t : F} (hdt : KaehlerDifferential.D K F t ≠ 0) :
    t ∉ pthPowers F ℓ := by
  intro h
  obtain ⟨x, rfl⟩ := (mem_pthPowers_iff F ℓ).mp h
  exact hdt (D_pow_char x)

theorem monic_eq_of_associated {p q : Polynomial F} (hp : p.Monic) (hq : q.Monic)
    (h : Associated p q) : p = q := eq_of_monic_of_associated hp hq h

theorem minpoly_pthPowers_natDegree_eq {t : F}
    (hdt : KaehlerDifferential.D K F t ≠ 0) :
    (minpoly (pthPowers F ℓ) t).natDegree = ℓ := by
  let z : pthPowers F ℓ := scalarPower t
  have noRoot (a : pthPowers F ℓ) : a ^ ℓ ≠ z := by
    intro eq
    have power : (a : F) ^ ℓ = t ^ ℓ := congrArg Subtype.val eq
    have same : (a : F) = t := frobenius_inj F ℓ power
    exact not_mem_pthPowers_of_D_ne_zero (ℓ := ℓ) hdt (same ▸ a.property)
  have irr : Irreducible (X ^ ℓ - C z) := irreducible_X_pow_sub_C_of_prime hℓ.out noRoot
  have root : aeval t (X ^ ℓ - C z) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self (t ^ ℓ)
  rw [← minpoly.eq_of_irreducible_of_monic irr root (monic_X_pow_sub_C _ hℓ.out.ne_zero),
    natDegree_X_pow_sub_C]

theorem span_singleton_eq_top_of_finrank_one
    {M : Type*} [AddCommGroup M] [Module F M]
    (h1 : Module.finrank F M = 1) {v : M} (hv : v ≠ 0) :
    Submodule.span F {v} = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv).mp h1 x
  exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩

theorem span_singleton_D_eq_top_of_isCurveOver [AlgebraicCurve.IsCurveOver K F] {t : F}
    (hdt : KaehlerDifferential.D K F t ≠ 0) :
    Submodule.span F {KaehlerDifferential.D K F t} = ⊤ :=
  span_singleton_eq_top_of_finrank_one IsCurveOver.finrank_kaehler hdt

section Powers

variable (t : F)

theorem independent
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ) :
    LinearIndependent (pthPowers F ℓ) (fun i : Fin ℓ => t ^ (i : ℕ)) := by
  have hi := linearIndependent_pow (K := ↥(pthPowers F ℓ)) t
  rw [hdeg] at hi
  exact hi

theorem coefficients_eq_zero_of_sum_mul_pow_eq_zero
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)
    (c : Fin ℓ → pthPowers F ℓ)
    (h : (∑ i : Fin ℓ, ((c i : F)) * t ^ (i : ℕ)) = 0) :
    ∀ i, c i = 0 := Fintype.linearIndependent_iff.mp (independent t hdeg) c h

variable (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)

include hsep hdeg in
theorem powers_card :
    Fintype.card (Fin ℓ) = finrank (pthPowers F ℓ) F := by
  have top : IntermediateField.adjoin (pthPowers F ℓ) {t} = ⊤ :=
    top_unique fun u _ => mem_adjoinPthPowers_of_isSeparable t hsep u
  have degree := (IntermediateField.adjoin.finrank (isIntegral_pthPowers (ℓ := ℓ) t)).trans hdeg
  rw [top] at degree
  exact (Fintype.card_fin ℓ).trans (degree.symm.trans
    (IntermediateField.topEquiv (F := ↥(pthPowers F ℓ)) (E := F)).toLinearEquiv.finrank_eq)

/-- Coordinates over the Frobenius image as a linear equivalence. -/
def powerCoordinateEquiv : F ≃ₗ[pthPowers F ℓ] (Fin ℓ → pthPowers F ℓ) :=
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ.out.pos⟩⟩
  (basisOfLinearIndependentOfCardEqFinrank (independent t hdeg) (powers_card t hsep hdeg)).equivFun

private theorem reconstruct (c : Fin ℓ → pthPowers F ℓ) :
    (powerCoordinateEquiv t hsep hdeg).symm c = ∑ i, (c i : F) * t ^ (i : ℕ) := by
  unfold powerCoordinateEquiv
  rw [Basis.equivFun_symm_apply, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl

/-- Coordinates of a function over the subfield of powers. -/
def powerCoefficients (u : F) : Fin ℓ → pthPowers F ℓ := powerCoordinateEquiv t hsep hdeg u

theorem powerCoefficients_spec (u : F) :
    u = ∑ i : Fin ℓ, ((powerCoefficients t hsep hdeg u i : F)) * t ^ (i : ℕ) := by
  exact ((powerCoordinateEquiv t hsep hdeg).symm_apply_apply u).symm.trans
    (reconstruct t hsep hdeg _)

theorem powerCoefficients_unique {u : F} {c : Fin ℓ → pthPowers F ℓ}
    (hc : u = ∑ i : Fin ℓ, ((c i : F)) * t ^ (i : ℕ)) :
    powerCoefficients t hsep hdeg u = c := by
  rw [← reconstruct t hsep hdeg] at hc
  rw [powerCoefficients, hc, LinearEquiv.apply_symm_apply]

theorem powerCoefficients_add (u v : F) :
    powerCoefficients t hsep hdeg (u + v)
      = powerCoefficients t hsep hdeg u + powerCoefficients t hsep hdeg v :=
  map_add (powerCoordinateEquiv t hsep hdeg) u v

theorem powerCoefficients_pow_mul (a : F) (u : F) :
    powerCoefficients t hsep hdeg (a ^ ℓ * u)
      = fun i => ⟨a ^ ℓ, (mem_pthPowers_iff F ℓ).mpr ⟨a, rfl⟩⟩
          * powerCoefficients t hsep hdeg u i :=
  map_smul (powerCoordinateEquiv t hsep hdeg) (scalarPower (ℓ := ℓ) a) u

end Powers

variable (t : F) in
theorem existsUnique_powerCoefficients
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)
    (u : F) :
    ∃! c : Fin ℓ → pthPowers F ℓ,
      u = ∑ i : Fin ℓ, ((c i : F)) * t ^ (i : ℕ) := ⟨_, powerCoefficients_spec t hsep hdeg u,
    fun _ eq => (powerCoefficients_unique t hsep hdeg eq).symm⟩

/-- Frobenius is bijective onto its image, without any perfection assumption. -/
def pthRoot (p : pthPowers F ℓ) : F := (frobeniusRingEquivRange F ℓ).symm p

theorem pthRoot_pow (p : pthPowers F ℓ) :
    (pthRoot p) ^ ℓ = (p : F) :=
  congrArg Subtype.val ((frobeniusRingEquivRange F ℓ).apply_symm_apply p)

theorem pthRoot_unique {p : pthPowers F ℓ} {g : F}
    (hg : g ^ ℓ = (p : F)) : pthRoot p = g := frobenius_inj F ℓ ((pthRoot_pow p).trans hg.symm)

theorem pthRoot_add (p q : pthPowers F ℓ) :
    pthRoot (p + q) = pthRoot p + pthRoot q := map_add (frobeniusRingEquivRange F ℓ).symm p q

theorem pthRoot_pow_mul (a : F) (p : pthPowers F ℓ) :
    pthRoot (⟨a ^ ℓ, (mem_pthPowers_iff F ℓ).mpr ⟨a, rfl⟩⟩ * p)
      = a * pthRoot p := by
  let e := frobeniusRingEquivRange F ℓ
  change (frobenius F ℓ).fieldRange at p
  change e.symm (e a * p) = a * e.symm p
  rw [map_mul, RingEquiv.symm_apply_apply]

/-- The differential of the parameter trivializes the differential line. -/
def differentialFrame (t : F) (hdt : D K F t ≠ 0)
    (hspan : Submodule.span F {D K F t} = ⊤) : F ≃ₗ[F] Ω[F⁄K] :=
  LinearEquiv.ofBijective ((LinearMap.id : F →ₗ[F] F).smulRight (D K F t))
    ⟨smul_left_injective F hdt, fun ω => Submodule.mem_span_singleton.mp
      (show ω ∈ Submodule.span F {D K F t} by rw [hspan]; exact Submodule.mem_top)⟩

/-- Coefficient of a differential in the parameter frame. -/
def differentialCoordinate (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤) (ω : Ω[F⁄K]) : F :=
  (differentialFrame t hdt hspan).symm ω

theorem differentialCoordinate_spec (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤) (ω : Ω[F⁄K]) :
    ω = differentialCoordinate t hdt hspan ω • KaehlerDifferential.D K F t :=
  ((differentialFrame t hdt hspan).apply_symm_apply ω).symm

theorem differentialCoordinate_unique (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤) {ω : Ω[F⁄K]} {w : F}
    (hw : ω = w • KaehlerDifferential.D K F t) :
    differentialCoordinate t hdt hspan ω = w := by
  rw [hw]
  exact (differentialFrame t hdt hspan).symm_apply_apply w

theorem existsUnique_differentialCoordinate (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (ω : Ω[F⁄K]) : ∃! w : F, ω = w • KaehlerDifferential.D K F t :=
  ⟨_, differentialCoordinate_spec t hdt hspan ω,
    fun _ eq => (differentialCoordinate_unique t hdt hspan eq).symm⟩

theorem differentialCoordinate_add (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤) (ω ω' : Ω[F⁄K]) :
    differentialCoordinate t hdt hspan (ω + ω')
      = differentialCoordinate t hdt hspan ω + differentialCoordinate t hdt hspan ω' :=
  map_add (differentialFrame t hdt hspan).symm ω ω'

theorem differentialCoordinate_smul (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤) (a : F) (ω : Ω[F⁄K]) :
    differentialCoordinate t hdt hspan (a • ω) = a * differentialCoordinate t hdt hspan ω :=
  map_smul (differentialFrame t hdt hspan).symm a ω

/-- Extract and untwist the coefficient of degree one below the characteristic. -/
def cartier (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)
    (ω : Ω[F⁄K]) : Ω[F⁄K] :=
  pthRoot (powerCoefficients t hsep hdeg (differentialCoordinate t hdt hspan ω)
    ⟨ℓ - 1, Nat.sub_lt hℓ.out.pos Nat.one_pos⟩) • D K F t

theorem cartier_add (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)
    (ω ω' : Ω[F⁄K]) :
    cartier (K := K) t hdt hspan hsep hdeg (ω + ω')
      = cartier (K := K) t hdt hspan hsep hdeg ω
        + cartier (K := K) t hdt hspan hsep hdeg ω' := by
  rw [cartier, cartier, cartier, differentialCoordinate_add, powerCoefficients_add,
    Pi.add_apply, pthRoot_add, add_smul]

theorem cartier_pow_smul (t : F) (hdt : KaehlerDifferential.D K F t ≠ 0)
    (hspan : Submodule.span F {KaehlerDifferential.D K F t} = ⊤)
    (hsep : ∀ x : F, IsSeparable (adjoinPthPowers (ℓ := ℓ) t).toSubfield x)
    (hdeg : (minpoly (pthPowers F ℓ) t).natDegree = ℓ)
    (a : F) (ω : Ω[F⁄K]) :
    cartier (K := K) t hdt hspan hsep hdeg (a ^ ℓ • ω)
      = a • cartier (K := K) t hdt hspan hsep hdeg ω := by
  rw [cartier, cartier, differentialCoordinate_smul, powerCoefficients_pow_mul,
    pthRoot_pow_mul, mul_smul]

end AlgebraicCurve.Cartier

end

namespace AlgebraicCurve

open KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (p : ℕ) [hp : Fact p.Prime] [CharP F p]
variable (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hC₁ : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hC₂ : ∀ f : F, C (D K F f) = 0)
    (hC₃ : ∀ f : F, C (f ^ (p - 1) • D K F f) = D K F f)

omit hp in
include hC₂ in
/-- Additivity and vanishing on exact forms alone kill the lower digits. -/
theorem annihilate_lower_digit (g : F) {i : ℕ} (hi : i + 1 < p) :
    C (g ^ i • D K F g) = 0 := by
  have nonzero : ((i + 1 : ℕ) : F) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff F p] at h
    exact hi.not_ge (Nat.le_of_dvd (Nat.succ_pos i) h)
  have scaled := hC₂ (g ^ (i + 1))
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, map_nsmul,
    ← Nat.cast_smul_eq_nsmul F] at scaled
  exact (smul_eq_zero.mp scaled).resolve_left nonzero

include hC₁ hC₂ hC₃ in
theorem cartier_apply_pDigits (t : F) (a : Fin p → F) :
    C ((∑ i : Fin p, a i ^ p * t ^ (i : ℕ)) • D K F t) =
      a ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩ • D K F t := by
  classical
  let last : Fin p := ⟨p - 1, Nat.sub_lt hp.out.pos Nat.one_pos⟩
  have digit (i : Fin p) : C (t ^ i.val • D K F t) = if i = last then D K F t else 0 := by
    split
    · subst i
      exact hC₃ t
    · rename_i ne
      have h : i.val ≠ p - 1 := fun e => ne (Fin.ext e)
      exact annihilate_lower_digit p C hC₂ t (by have := i.isLt; omega)
  simp only [Finset.sum_smul, map_sum, mul_smul, hC₁, digit, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, last]

end AlgebraicCurve
