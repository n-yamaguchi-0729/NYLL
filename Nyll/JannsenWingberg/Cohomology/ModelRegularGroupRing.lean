/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelRegularCupTrace
public import Nyll.JannsenWingberg.Cohomology.TwistedGroupAlgebra
public import Nyll.JannsenWingberg.Cohomology.WildAuxiliaryCoefficients

/-! # The group-ring coefficients of the actual regular cup trace -/

public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

section Coefficients

variable {R Δ : Type*} [CommRing R] [Group Δ] [Fintype Δ]

/-- The identity coefficient of the twisted product is the weighted pointwise
pairing of the two original coefficient functions. -/
theorem coefficient_pairing_eq_sum (η : Δ →* Rˣ) (x y : R[Δ]) :
    (x * twistedGroupAlgebraStar η y).coeff 1 =
      ∑ g : Δ, (η g : R) * (x.coeff g * y.coeff g) := by
  classical
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero, mul_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      Finset.sum_const_zero]
  | add y z hy hz =>
    simp only [map_add, mul_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finset.sum_add_distrib, hy, hz]
  | single g v =>
    rw [twistedGroupAlgebraStar_single, MonoidAlgebra.coeff_mul_single_apply, inv_inv, one_mul]
    have hSum : (∑ u : Δ, (η u : R) * (x.coeff u * (MonoidAlgebra.single g v).coeff u)) =
        (η g : R) * (x.coeff g * v) := by
      rw [Finset.sum_eq_single g]
      · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro a _ ha
        rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne ha, mul_zero, mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_univ g)).elim
    rw [hSum]
    ring

/-- A right-translation kernel gives the twisted coefficient pairing of the
skew difference of its ordinary inverse and its twisted adjoint. -/
theorem weightedDeterminant_eq_twistedCoefficient (η : Δ →* Rˣ) (d x y : R[Δ]) :
    let q := twistedGroupAlgebraStar (1 : Δ →* Rˣ) d
    let d' := twistedGroupAlgebraStar η q - q
    (x * d' * twistedGroupAlgebraStar η y).coeff 1 =
      ∑ g : Δ, (η g : R) * (x.coeff g * (y * q).coeff g - y.coeff g * (x * q).coeff g) := by
  intro q d'
  change (x * (twistedGroupAlgebraStar η q - q) * twistedGroupAlgebraStar η y).coeff 1 = _
  rw [mul_sub, sub_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    mul_assoc x, ← twistedGroupAlgebraStar_mul, coefficient_pairing_eq_sum,
    coefficient_pairing_eq_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_comm]

/-- The weighted determinant sum for every regular coordinate equals the
ordered group-ring block form. The odd head uses the same skew kernel, and
all remaining pairs use the original adjacent coordinate indices. -/
theorem regularBlocks_trace_eq_groupRing
    (χ : Δ →* Rˣ) (n : ℕ) (c : R[Δ]) (A B : Fin n → R[Δ]) :
    let q := twistedGroupAlgebraStar (1 : Δ →* Rˣ) c
    let D := twistedGroupAlgebraStar χ⁻¹ q - q
    let pad (V : Fin n → R[Δ]) (j : ℕ) := if hj : j < n then V ⟨j, hj⟩ else 0
    let C (z : Δ) :=
      (if n % 2 = 0 then 0 else
        (pad A 0).coeff z * (pad B 0 * q).coeff z -
          (pad B 0).coeff z * (pad A 0 * q).coeff z) +
      ∑ j ∈ Finset.range (n / 2),
        ((pad A (n % 2 + 2 * j)).coeff z * (pad B (n % 2 + 2 * j + 1)).coeff z -
          (pad B (n % 2 + 2 * j)).coeff z * (pad A (n % 2 + 2 * j + 1)).coeff z)
    modelCharacterTrace χ C =
      (if n % 2 = 0 then 0 else
        (pad A 0 * D * twistedGroupAlgebraStar χ⁻¹ (pad B 0)).coeff 1) +
      ∑ j ∈ Finset.range (n / 2),
        (pad A (n % 2 + 2 * j) *
            twistedGroupAlgebraStar χ⁻¹ (pad B (n % 2 + 2 * j + 1)) -
          pad A (n % 2 + 2 * j + 1) *
            twistedGroupAlgebraStar χ⁻¹ (pad B (n % 2 + 2 * j))).coeff 1 := by
  intro q D pad C
  have hPair (i j : ℕ) :
      (∑ z : Δ, (↑((χ z)⁻¹) : R) *
        ((pad A i).coeff z * (pad B j).coeff z -
          (pad B i).coeff z * (pad A j).coeff z)) =
      (pad A i * twistedGroupAlgebraStar χ⁻¹ (pad B j) -
        pad A j * twistedGroupAlgebraStar χ⁻¹ (pad B i)).coeff 1 := by
    simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coefficient_pairing_eq_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    change (↑((χ z)⁻¹) : R) *
      ((pad A i).coeff z * (pad B j).coeff z -
        (pad B i).coeff z * (pad A j).coeff z) =
      (↑((χ z)⁻¹) : R) * ((pad A i).coeff z * (pad B j).coeff z) -
        (↑((χ z)⁻¹) : R) * ((pad A j).coeff z * (pad B i).coeff z)
    ring
  change (∑ z : Δ, (↑((χ z)⁻¹) : R) *
    ((if n % 2 = 0 then 0 else
      (pad A 0).coeff z * (pad B 0 * q).coeff z -
        (pad B 0).coeff z * (pad A 0 * q).coeff z) +
      ∑ j ∈ Finset.range (n / 2),
        ((pad A (n % 2 + 2 * j)).coeff z * (pad B (n % 2 + 2 * j + 1)).coeff z -
          (pad B (n % 2 + 2 * j)).coeff z * (pad A (n % 2 + 2 * j + 1)).coeff z))) = _
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply congrArg₂ (· + ·)
  · by_cases he : n % 2 = 0
    · simp only [ite_eq_left he, mul_zero, Finset.sum_const_zero]
    · simp only [ite_eq_right he]
      exact (weightedDeterminant_eq_twistedCoefficient χ⁻¹ c (pad A 0) (pad B 0)).symm
  · apply Finset.sum_congr rfl
    intro j _
    exact hPair (n % 2 + 2 * j) (n % 2 + 2 * j + 1)

end Coefficients

section RightTranslation

variable {R Δ : Type*} [CommRing R] [Group Δ]

/-- The group-algebra lift of right translation acts by multiplication with the
ordinary inverse kernel. This calculation is independent of the modulus or
of the presentation parameters. -/
theorem rightTranslation_groupRing_lift_apply (k x : R[Δ]) (g : Δ) :
    let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction
    let f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
    let F := MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ f
    (F k (fun u => x.coeff u)) g =
      (x * twistedGroupAlgebraStar (1 : Δ →* Rˣ) k).coeff g := by
  intro ρ f F
  induction k using MonoidAlgebra.induction_linear with
  | zero =>
    simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, mul_zero,
      MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  | add k l hk hl =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, mul_add,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, hk, hl]
  | single u v =>
    change (MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ f
      (MonoidAlgebra.single u v) (fun t => x.coeff t)) g = _
    rw [MonoidAlgebra.lift_single, LinearMap.smul_apply, Pi.smul_apply,
      twistedGroupAlgebraStar_single]
    change v * x.coeff (g * u) =
      (x * MonoidAlgebra.single u⁻¹ (v * (1 : R))).coeff g
    rw [mul_one, MonoidAlgebra.coeff_mul_single_apply, inv_inv, mul_comm]

/-- The same algebra lift sends a finite geometric group-ring sum to the
weighted average of the original right-translation action. -/
theorem rightTranslation_groupRing_lift_average
    (u : Δ) (b den : R) (N : ℕ) (x : Δ → R) :
    let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction
    let f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
    let F := MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ f
    F (den • ∑ j ∈ Finset.range N, MonoidAlgebra.single (u ^ 2) b ^ j) x =
      weightedInertiaAverage ρ b (u ^ 2) N den x := by
  intro ρ f F
  rw [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  change den • (∑ j ∈ Finset.range N, F (MonoidAlgebra.single (u ^ 2) b ^ j) x) =
    den • ∑ j ∈ Finset.range N, b ^ j • ρ ((u ^ 2) ^ j) x
  apply congrArg (den • ·)
  apply Finset.sum_congr rfl
  intro j _
  rw [MonoidAlgebra.single_pow]
  change MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ f
    (MonoidAlgebra.single ((u ^ 2) ^ j) (b ^ j)) x = _
  rw [MonoidAlgebra.lift_single, LinearMap.smul_apply]
  rfl

end RightTranslation

namespace Model

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable (p : ℕ) [Fact p.Prime]
variable {Δ : Type*} [Group Δ] [Fintype Δ] [DecidableEq Δ]
  [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The coefficients of the actual auxiliary profile are the coefficients of the
four-term group-ring element, and the regular basis-pair trace takes their
cyclotomic weighted difference. -/
theorem modelCharacterTrace_auxiliary_groupRing
    (h : ℤ_[p]ˣ) (σ τ : Δ) (e : ℕ) (χ : Δ →* (ZMod (p ^ 1))ˣ) (γ : Δ) :
    let R := ZMod (p ^ 1)
    let s := profinitePower σ π₂
    let t := profinitePower τ π₂
    let U := t ^ (p + 1)
    let V := s * t ^ ((p - 1) / 2)
    let Z := t ^ ((p + 1) / 2)
    let h₂ := h ^ (zHatReduction (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) π₂).val
    let b₁ := PadicInt.toZModPow (p := p) 1 (↑((h₂⁻¹) ^ (p + 1)) : ℤ_[p])
    let b₂ := PadicInt.toZModPow (p := p) 1 (↑((h₂⁻¹) ^ ((p - 1) / 2)) : ℤ_[p])
    let n := e * (p - 1)
    let i := MonoidAlgebra.of R Δ
    let A (u : Δ) (b : R) := (n : R)⁻¹ • ∑ j ∈ Finset.range n, MonoidAlgebra.single (u ^ 2) b ^ j
    let d := i U + i V * A U b₁ + (i (s * Z) + i Z) * A V b₂ * A U b₁
    let Y := wildAuxiliaryRegularProfile p h (MonoidHom.id Δ) σ τ e
    let basis (g z : Δ) : R := if z = g then 1 else 0
    (∀ x : R[Δ], Y (fun g => x.coeff g) =
      fun g => (x * twistedGroupAlgebraStar (1 : Δ →* Rˣ) d).coeff g) ∧
    modelCharacterTrace χ (fun z => basis 1 z * Y (basis γ) z - basis γ z * Y (basis 1) z) =
      d.coeff γ - (↑(χ γ)⁻¹ : R) * d.coeff γ⁻¹ := by
  intro R s t U V Z h₂ b₁ b₂ n i A d Y basis
  let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction
  let f := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  let F := MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ f
  have hCoeff (u : Δ) (x : R[Δ]) : (F x (basis u)) 1 = x.coeff u := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply, MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, Pi.add_apply, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, hx, hy]
    | single g v =>
      change (MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ f
        (MonoidAlgebra.single g v) (basis u)) 1 = _
      rw [MonoidAlgebra.lift_single, LinearMap.smul_apply, Pi.smul_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply]
      change v * basis u (1 * g) = _
      by_cases hgu : g = u
      · simp only [one_mul, basis, hgu, ite_true, mul_one]
      · simp only [one_mul, basis, hgu, ite_false, mul_zero]
  have hLift (u : Δ) : F (i u) = f u := MonoidAlgebra.lift_of f u
  have hAvg (u : Δ) (b : R) (x : Δ → R) :
      F (A u b) x = weightedInertiaAverage ρ b (u ^ 2) n ((n : R)⁻¹) x :=
    rightTranslation_groupRing_lift_average u b ((n : R)⁻¹) n x
  have hProfile (x : Δ → R) : F d x = Y x := by
    change F (i U + i V * A U b₁ + (i (s * Z) + i Z) * A V b₂ * A U b₁) x = _
    simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hLift, hAvg]
    have hSZ (y : Δ → R) : f s (f Z y) = f (s * Z) y := by rw [map_mul]; rfl
    rw [hSZ, ← add_assoc]
    rfl
  have hKernel (k x : R[Δ]) (g : Δ) :
      (F k (fun u => x.coeff u)) g =
        (x * twistedGroupAlgebraStar (1 : Δ →* Rˣ) k).coeff g :=
    rightTranslation_groupRing_lift_apply k x g
  refine ⟨?_, ?_⟩
  · intro x
    funext g
    rw [← hProfile, hKernel]
  have hBasis (g : Δ) : Y (basis g) 1 = d.coeff g := by rw [← hProfile, hCoeff]
  have hTrace := modelCharacterTrace_auxiliary_basis p h (MonoidHom.id Δ) σ τ e χ γ
  change modelCharacterTrace χ (fun z => basis 1 z * Y (basis γ) z - basis γ z * Y (basis 1) z) =
    Y (basis γ) 1 - (↑(χ γ)⁻¹ : R) * Y (basis γ⁻¹) 1 at hTrace
  rwa [hBasis, hBasis] at hTrace

end Model


namespace FiniteExtensionModel

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable (p s : ℕ) [Fact p.Prime]
variable {Δ : Type*} [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]

/-- The actual auxiliary word for arbitrary finite-extension parameters has
exactly the four-term group-ring kernel with the original inverse-character
coefficients. Its determinant trace is the twisted skew difference of that
same kernel, with no change of Frobenius, integer exponents, or lift function. -/
theorem wildAuxiliary_groupRing
    (hp : 2 < p) (f : ℕ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (q : TamePresentation.Carrier (p ^ f) →ₜ* Δ)
    (χ : Δ →* (ZMod (p ^ s))ˣ)
    (hβ : ∀ t, PadicInt.toZModPow s (β t : ℤ_[p]) =
      (↑((χ (q t))⁻¹) : ZMod (p ^ s))) :
    let R := ZMod (p ^ s)
    let σ := q (TamePresentation.sigma (p ^ f))
    let τ := q (TamePresentation.tau (p ^ f))
    let σ₂ := profinitePower σ π₂
    let τ₂ := profinitePower τ π₂
    let U := τ₂ ^ (p + 1)
    let V := σ₂ * τ₂ ^ a
    let W := σ₂ * τ₂ ^ b
    let Z := τ₂ ^ ((p + 1) / 2)
    let N := Nat.card (Subgroup.zpowers τ₂ ⊔ Subgroup.zpowers σ₂ : Subgroup Δ) * (p - 1)
    let i := MonoidAlgebra.of R Δ
    let A (t : Δ) := (N : R)⁻¹ • ∑ j ∈ Finset.range N,
      MonoidAlgebra.single (t ^ 2) (↑((χ t)⁻¹) : R) ^ j
    let d := i U + i V * A U + (i W + i Z) * A V * A U
    let q₀ := twistedGroupAlgebraStar (1 : Δ →* Rˣ) d
    let D := twistedGroupAlgebraStar χ⁻¹ q₀ - q₀
    let ρ : Δ →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction
    let P (t : Δ) (z : Δ → R) :=
      weightedInertiaAverage ρ (↑((χ t)⁻¹) : R) (t ^ 2) N (N : R)⁻¹ z
    let Y (z : Δ → R) :=
      ρ U z + ρ V (P U z) + ρ W (P V (P U z)) + ρ Z (P V (P U z))
    let E := Multiplicative (Δ → R) ⋊[multiplicativeLinearAction ρ] Δ
    let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
    let : TopologicalSpace E := ⊥
    let : DiscreteTopology E := ⟨rfl⟩
    (∀ x : R[Δ],
      wildAuxiliary p f β a b (SemidirectProduct.inr σ : E) (SemidirectProduct.inr τ)
        (SemidirectProduct.inl (Multiplicative.ofAdd (fun z => x.coeff z))) =
          SemidirectProduct.inl (Multiplicative.ofAdd (fun z => (x * q₀).coeff z))) ∧
      (∀ x y : R[Δ],
        modelCharacterTrace χ (fun z => x.coeff z * (y * q₀).coeff z -
          y.coeff z * (x * q₀).coeff z) =
            (x * D * twistedGroupAlgebraStar χ⁻¹ y).coeff 1) ∧
      ∀ (x : R[Δ]) (z : Δ), Y (fun t => x.coeff t) z = (x * q₀).coeff z := by
  intro R σ τ σ₂ τ₂ U V W Z N i A d q₀ D ρ P Y E instFinite instTop instDisc
  let r := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
  let F := MonoidAlgebra.lift R (Module.End R (Δ → R)) Δ r
  have hLift (t : Δ) : F (i t) = r t := MonoidAlgebra.lift_of r t
  have hAvg (t : Δ) (z : Δ → R) : F (A t) z = P t z :=
    rightTranslation_groupRing_lift_average t (↑((χ t)⁻¹) : R) ((N : R)⁻¹) N z
  have hProfile (z : Δ → R) :
      F d z = ρ U z + ρ V (P U z) + ρ W (P V (P U z)) + ρ Z (P V (P U z)) := by
    change F (i U + i V * A U + (i W + i Z) * A V * A U) z = _
    simp only [map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hLift, hAvg]
    exact (add_assoc _ _ _).symm
  have hY (x : R[Δ]) (z : Δ) :
      Y (fun t => x.coeff t) z = (x * q₀).coeff z :=
    (congrFun (hProfile (fun t => x.coeff t)) z).symm.trans
      (rightTranslation_groupRing_lift_apply d x z)
  refine ⟨?_, ?_, hY⟩
  · intro x
    have hAux := wildAuxiliary_eq_weightedInertiaAverages p s ρ hp f β a b q χ hβ
      (fun z => x.coeff z)
    change wildAuxiliary p f β a b (SemidirectProduct.inr σ : E) (SemidirectProduct.inr τ)
      (SemidirectProduct.inl (Multiplicative.ofAdd (fun z => x.coeff z))) =
        SemidirectProduct.inl (Multiplicative.ofAdd
          (ρ U (fun z => x.coeff z) + ρ V (P U (fun z => x.coeff z)) +
            ρ W (P V (P U (fun z => x.coeff z))) +
              ρ Z (P V (P U (fun z => x.coeff z))))) at hAux
    rw [hAux, ← hProfile]
    apply congrArg SemidirectProduct.inl
    apply congrArg Multiplicative.ofAdd
    funext z
    exact rightTranslation_groupRing_lift_apply d x z
  · intro x y
    exact (weightedDeterminant_eq_twistedCoefficient χ⁻¹ d x y).symm

end FiniteExtensionModel

end JannsenWingberg
