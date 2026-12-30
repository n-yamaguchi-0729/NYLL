/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Residues from an overlap expansion

A monomial shift reduces the Laurent product rule to multiplication by
a regular series. The residue map on differentials is the composite of
the universal lift of this derivation and coefficient extraction.
-/

@[expose] public section

noncomputable section

universe u v

namespace LaurentSeries

variable (R : Type*) [CommRing R]

theorem derivative_coeff (x : LaurentSeries R) (n : ℤ) :
    (derivative R x).coeff n = (n + 1) • x.coeff (n + 1) := by
  simp only [derivative_apply, hasseDeriv_coeff, Nat.cast_one, Ring.choose_one_right]

theorem derivative_single_one_mul (n : ℤ) (x : LaurentSeries R) :
    derivative R (HahnSeries.single n (1 : R) * x) =
      HahnSeries.single (n - 1) (n : R) * x + HahnSeries.single n (1 : R) * derivative R x := by
  ext m
  simp only [HahnSeries.coeff_add, derivative_coeff, HahnSeries.coeff_single_mul, one_mul,
    zsmul_eq_mul]
  rw [show m - (n - 1) = m + 1 - n by omega, show m - n + 1 = m + 1 - n by omega]
  rw [← add_mul, ← Int.cast_add, add_comm n, sub_add_cancel]

theorem coeff_ofPowerSeries_of_neg (p : PowerSeries R) {m : ℤ} (hm : m < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff m = 0 := by
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, rfl⟩
  exact (Int.natCast_nonneg n).not_gt hm

theorem derivative_ofPowerSeries (p : PowerSeries R) :
    derivative R (HahnSeries.ofPowerSeries ℤ R p) =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative p) := by
  ext i
  rw [derivative_coeff]
  cases i with
  | ofNat n =>
    change ((n : ℤ) + 1) • (HahnSeries.ofPowerSeries ℤ R p).coeff ((n : ℤ) + 1) =
      (HahnSeries.ofPowerSeries ℤ R (PowerSeries.derivative p)).coeff (n : ℤ)
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega, HahnSeries.ofPowerSeries_apply_coeff,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_derivative, zsmul_eq_mul]
    push_cast
    ring
  | negSucc n =>
    rw [coeff_ofPowerSeries_of_neg R (PowerSeries.derivative p) (by omega)]
    cases n with
    | zero => rw [show Int.negSucc 0 + 1 = 0 by omega, zero_smul]
    | succ n => rw [coeff_ofPowerSeries_of_neg R p (by omega), smul_zero]

private theorem monomialFactor (x : LaurentSeries R) :
    ∃ (n : ℤ) (p : PowerSeries R),
      HahnSeries.single n (1 : R) * HahnSeries.ofPowerSeries ℤ R p = x :=
  ⟨x.order, x.powerSeriesPart, single_order_mul_powerSeriesPart x⟩

private theorem regularFactor (x : LaurentSeries R) (p : PowerSeries R) :
    derivative R (x * HahnSeries.ofPowerSeries ℤ R p) =
      x * derivative R (HahnSeries.ofPowerSeries ℤ R p) +
        derivative R x * HahnSeries.ofPowerSeries ℤ R p := by
  obtain ⟨n, q, rfl⟩ := monomialFactor R x
  rw [mul_assoc, ← map_mul]
  simp only [derivative_single_one_mul, derivative_ofPowerSeries, PowerSeries.derivative.leibniz,
    smul_eq_mul]
  simp only [map_add, map_mul]
  ring

theorem derivative_mul_def (x y : LaurentSeries R) :
    derivative R (x * y) = x * derivative R y + derivative R x * y := by
  obtain ⟨n, q, rfl⟩ := monomialFactor R y
  rw [mul_left_comm x, derivative_single_one_mul,
    regularFactor, derivative_single_one_mul]
  ring

/-- The residue of a Laurent series, given by its coefficient of exponent `-1`. -/
def residue : LaurentSeries R →ₗ[R] R := HahnSeries.coeff.linearMap (-1)

@[simp] theorem residue_apply (x : LaurentSeries R) : residue R x = x.coeff (-1) := rfl

theorem residue_ofPowerSeries (p : PowerSeries R) : residue R (HahnSeries.ofPowerSeries ℤ R p) =
  0 :=
  coeff_ofPowerSeries_of_neg R p (by norm_num)

theorem residue_ofPowerSeries_mul_derivative_ofPowerSeries (p q : PowerSeries R) :
    residue R (HahnSeries.ofPowerSeries ℤ R p * derivative R (HahnSeries.ofPowerSeries ℤ R q)) =
      0 := by
  rw [derivative_ofPowerSeries, ← map_mul, residue_ofPowerSeries]

theorem residue_single_neg_one_mul_derivative_single_one :
    residue R (HahnSeries.single (-1) (1 : R) * derivative R (HahnSeries.single 1 (1 : R))) = 1
      := by
  have dx := derivative_coeff R (HahnSeries.single 1 (1 : R)) 0
  rw [residue_apply, HahnSeries.coeff_single_mul, one_mul, sub_self, dx]
  norm_num [HahnSeries.coeff_single]

theorem map_derivative {S : Type*} [CommRing S] (τ : R →+* S) (x : LaurentSeries R) :
    (derivative R x).map τ = derivative S (x.map τ) := by
  ext n
  rw [HahnSeries.map_coeff, derivative_coeff, derivative_coeff, HahnSeries.map_coeff, map_zsmul]

theorem residue_map {S : Type*} [CommRing S] (τ : R →+* S) (x : LaurentSeries R) :
    residue S (x.map τ) = τ (residue R x) := by
  rw [residue_apply, HahnSeries.map_coeff, residue_apply]

end LaurentSeries

namespace TwoChartCech.Cover

variable {R : Type u} [CommRing R]

/-- A scalar-compatible expansion on the intersection of two charts. -/
structure LaurentChart (𝒰 : Cover.{u, v} R) where
  /-- Expansion on the overlap. -/
  expand : 𝒰.A01 →+* LaurentSeries R
  /-- Scalars expand as constant series. -/
  expand_algebraMap : ∀ r : R, expand (algebraMap R 𝒰.A01 r) = HahnSeries.C r

namespace LaurentChart

variable {𝒰 : Cover.{u, v} R} (Λ : 𝒰.LaurentChart)

/-- The action of the overlap ring on Laurent series through the expansion homomorphism. -/
abbrev expandModule : Module 𝒰.A01 (LaurentSeries R) := Module.compHom (LaurentSeries R) Λ.expand

theorem expand_smul (r : R) (a : 𝒰.A01) : Λ.expand (r • a) = r • Λ.expand a := by
  rw [Algebra.smul_def, map_mul, expand_algebraMap, HahnSeries.C_mul_eq_smul]

theorem isScalarTower_expandModule :
    let := Λ.expandModule
    IsScalarTower R 𝒰.A01 (LaurentSeries R) :=
  let := Λ.expandModule
  ⟨fun r a x => by
    change Λ.expand (r • a) * x = r • (Λ.expand a * x)
    rw [expand_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]⟩

/-- The expansion homomorphism viewed as an `R`-linear map. -/
def expandLinear : 𝒰.A01 →ₗ[R] LaurentSeries R where
  toFun := Λ.expand
  map_add' := map_add _
  map_smul' := Λ.expand_smul

@[simp] theorem expandLinear_apply (a : 𝒰.A01) : Λ.expandLinear a = Λ.expand a := rfl

/-- Differentiate the Laurent expansion to obtain a derivation of the overlap ring. -/
def expandDerivation :
    let := Λ.expandModule
    Derivation R 𝒰.A01 (LaurentSeries R) :=
  let := Λ.expandModule
  Derivation.mk' (LaurentSeries.derivative R ∘ₗ Λ.expandLinear) fun f g => by
    change LaurentSeries.derivative R (Λ.expand (f * g)) =
      Λ.expand f * LaurentSeries.derivative R (Λ.expand g) + Λ.expand g *
        LaurentSeries.derivative R (Λ.expand f)
    rw [map_mul, LaurentSeries.derivative_mul_def, mul_comm (LaurentSeries.derivative R
      (Λ.expand f))]

theorem expandDerivation_apply (f : 𝒰.A01) :
    let := Λ.expandModule
    Λ.expandDerivation f = LaurentSeries.derivative R (Λ.expand f) := rfl

/-- The linear map on Kaehler differentials induced by differentiating Laurent expansions. -/
def expandKaehler :
    let := Λ.expandModule
    Ω[𝒰.A01⁄R] →ₗ[𝒰.A01] LaurentSeries R :=
  let := Λ.expandModule
  have := Λ.isScalarTower_expandModule
  Λ.expandDerivation.liftKaehlerDifferential

theorem expandKaehler_D (g : 𝒰.A01) :
    let := Λ.expandModule
    Λ.expandKaehler (KaehlerDifferential.D R 𝒰.A01 g) =
      LaurentSeries.derivative R (Λ.expand g) := by
  intro moduleOverlap
  have := Λ.isScalarTower_expandModule
  exact Λ.expandDerivation.liftKaehlerDifferential_comp_D g

theorem expandKaehler_smul_D (f g : 𝒰.A01) :
    let := Λ.expandModule
    Λ.expandKaehler (f • KaehlerDifferential.D R 𝒰.A01 g) = Λ.expand f *
      LaurentSeries.derivative R (Λ.expand g) := by
  intro moduleOverlap
  rw [LinearMap.map_smul]
  exact congrArg (fun x : LaurentSeries R => Λ.expand f * x) (Λ.expandKaehler_D g)

/-- Extract the coefficient of degree minus one after passing to differentials. -/
def residue : Ω[𝒰.A01⁄R] →ₗ[R] R :=
  let := Λ.expandModule
  have := Λ.isScalarTower_expandModule
  (LaurentSeries.residue R).comp (Λ.expandKaehler.restrictScalars R)

theorem residue_apply (ω : Ω[𝒰.A01⁄R]) :
    let := Λ.expandModule
    Λ.residue ω = (Λ.expandKaehler ω).coeff (-1) := rfl

theorem residue_smul_D (f g : 𝒰.A01) :
    Λ.residue (f • KaehlerDifferential.D R 𝒰.A01 g) =
      (Λ.expand f * LaurentSeries.derivative R (Λ.expand g)).coeff (-1) := by
  rw [residue_apply, expandKaehler_smul_D]

theorem residue_D (g : 𝒰.A01) :
    Λ.residue (KaehlerDifferential.D R 𝒰.A01 g) = (LaurentSeries.derivative R (Λ.expand
      g)).coeff (-1) := by
  rw [residue_apply, expandKaehler_D]

/-- Every element from `B` expands as a power series under the map `ρ`. -/
def IsRegular {B : Type*} [CommRing B] [Algebra R B] (ρ : B →ₐ[R] 𝒰.A01) : Prop :=
  ∀ b : B, Λ.expand (ρ b) ∈ (HahnSeries.ofPowerSeries ℤ R).range

end LaurentChart

/-- The two-chart cover with Laurent-series rings on the overlap and first chart, and a
power-series ring on the second chart. -/
def formalDisc (R : Type u) [CommRing R] : Cover.{u, u} R :=
  let _ : Algebra R (LaurentSeries R) := (HahnSeries.C : R →+* LaurentSeries R).toAlgebra
  { A0 := LaurentSeries R
    A1 := PowerSeries R
    A01 := LaurentSeries R
    ρ0 := AlgHom.id R _
    ρ1 := { (HahnSeries.ofPowerSeries ℤ R) with
      commutes' := fun r => by
        change HahnSeries.ofPowerSeries ℤ R (algebraMap R (PowerSeries R) r) = HahnSeries.C r
        rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C] } }

/-- The Laurent chart on `formalDisc R` with identity expansion on the overlap ring. -/
def formalDiscChart (R : Type u) [CommRing R] : (formalDisc R).LaurentChart where
  expand := RingHom.id _
  expand_algebraMap _ := rfl

/-- A coordinate from the regular chart and its logarithmic residue. -/
theorem formalDiscChart_parameter (R : Type u) [CommRing R] :
    ∃ t : (formalDisc R).A1,
      (formalDiscChart R).expand ((formalDisc R).ρ1 t) = HahnSeries.single 1 1 ∧
      (formalDiscChart R).residue
        (SMul.smul (M := (formalDisc R).A01) (HahnSeries.single (-1) (1 : R))
          (KaehlerDifferential.D R (formalDisc R).A01 ((formalDisc R).ρ1 t))) = 1 := by
  refine ⟨PowerSeries.X, HahnSeries.ofPowerSeries_X, ?_⟩
  refine ((formalDiscChart R).residue_smul_D (HahnSeries.single (-1) (1 : R))
    ((formalDisc R).ρ1 PowerSeries.X)).trans ?_
  change (HahnSeries.single (-1) (1 : R) *
    LaurentSeries.derivative R (HahnSeries.ofPowerSeries ℤ R PowerSeries.X)).coeff (-1) = 1
  rw [HahnSeries.ofPowerSeries_X]
  exact LaurentSeries.residue_single_neg_one_mul_derivative_single_one R

end TwoChartCech.Cover

namespace TwoChartCech.Cover.LaurentChart

variable {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R}

/-- Finite jets are realized on the chart and their kernels are the point ideal powers. -/
structure IsCompletionAlong (Λ : 𝒰.LaurentChart) {B : Type*} [CommRing B] [Algebra R B]
    (ρ : B →ₐ[R] 𝒰.A01) (e : B →ₐ[R] R) : Prop where
  /-- Regular functions have no negative coefficients. -/
  isRegular : Λ.IsRegular ρ
  /-- Every truncated power series lifts to the chart. -/
  exists_coeff_eq : ∀ (n : ℕ) (p : PowerSeries R), ∃ b : B,
    ∀ k : ℕ, k < n → (Λ.expand (ρ b)).coeff (k : ℤ) = PowerSeries.coeff k p
  /-- Vanishing to order n detects the nth power of the point ideal. -/
  forall_coeff_eq_zero_iff : ∀ (n : ℕ) (b : B),
    (∀ k : ℕ, k < n → (Λ.expand (ρ b)).coeff (k : ℤ) = 0) ↔ b ∈ RingHom.ker e.toRingHom ^ n

end TwoChartCech.Cover.LaurentChart

theorem PowerSeries.forall_coeff_eq_zero_iff_mem_ker_constantCoeff_pow (R : Type*) [CommRing R]
  (n : ℕ)
    (a : PowerSeries R) :
    (∀ k : ℕ, k < n → PowerSeries.coeff k a = 0) ↔ a ∈ RingHom.ker (PowerSeries.constantCoeff (R
      := R)) ^ n := by
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := R)) = Ideal.span {PowerSeries.X} := by
    ext φ
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  rw [hker, Ideal.span_singleton_pow, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]

namespace TwoChartCech.Cover

/-- The algebra homomorphism from the power-series chart to `R` given by the constant
coefficient. -/
def formalDiscPoint (R : Type u) [CommRing R] : (formalDisc R).A1 →ₐ[R] R :=
  { (PowerSeries.constantCoeff : PowerSeries R →+* R) with
    commutes' := fun r => by
      change PowerSeries.constantCoeff (algebraMap R (PowerSeries R) r) = r
      rw [PowerSeries.algebraMap_eq]
      exact PowerSeries.constantCoeff_C r }

theorem formalDiscChart_isCompletionAlong (R : Type u) [CommRing R] :
    (formalDiscChart R).IsCompletionAlong (formalDisc R).ρ1 (formalDiscPoint R) where
  isRegular := fun p => ⟨p, rfl⟩
  exists_coeff_eq n p := ⟨p, fun k _ => HahnSeries.ofPowerSeries_apply_coeff p k⟩
  forall_coeff_eq_zero_iff n a := by
    change (∀ k : ℕ, k < n → (HahnSeries.ofPowerSeries ℤ R a).coeff (k : ℤ) = 0) ↔ _
    refine Iff.trans ?_ (PowerSeries.forall_coeff_eq_zero_iff_mem_ker_constantCoeff_pow R n a)
    refine forall_congr' fun k => imp_congr_right fun _ => ?_
    exact eq_iff_eq_cancel_right.mpr (HahnSeries.ofPowerSeries_apply_coeff a k)


end TwoChartCech.Cover

end
