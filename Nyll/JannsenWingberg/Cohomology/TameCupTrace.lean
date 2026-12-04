/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Nyll.ProCGroups.WreathProducts
public import Nyll.JannsenWingberg.Cohomology.FiniteCyclicCarry
public import Nyll.JannsenWingberg.Cohomology.FiniteRelatorEvaluation
public import Nyll.JannsenWingberg.Cohomology.Heisenberg
public import Nyll.JannsenWingberg.Cohomology.ModelCharacterTrace

/-!
# The tame cup product on the wild relator

In the determinant lift of the unramified and cyclotomic characters, Frobenius
has its carry on the first coordinate line, and the wild generator is on the
second coordinate line. The normalized inertia word preserves the cyclotomic
profile. The signed determinant left in the wild relator has weighted trace
equal to the negative of the inertia degree times the cyclotomic coefficient.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ProCGroups.WreathProducts

namespace JannsenWingberg

variable (p : ℕ) [Fact p.Prime]

local notation "R[" p "]" => ZMod (p ^ 1)
local notation "red[" p "]" => PadicInt.toZModPow (p := p) 1

variable {T Δ : Type*} [Group T] [Group Δ] [Finite T]
variable [MulAction T Δ] [TopologicalSpace T] [DiscreteTopology T]
variable {half : R[p]}

local notation "W[" half ", " Δ ", " T "]" => PermutationalWreathProduct (Heisenberg half) Δ T

variable [TopologicalSpace W[half, Δ, T]] [IsTopologicalGroup W[half, Δ, T]]
  [CompactSpace W[half, Δ, T]] [T2Space W[half, Δ, T]] [TotallyDisconnectedSpace W[half, Δ, T]]

variable [Finite Δ]

private theorem angleWord_cyclotomic_axis
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (τ : T) (h : ℤ_[p]ˣ) (a : Δ → R[p]) (e : ℕ)
    (he : 0 < e) (hpe : ¬ p ∣ e) (heτ : τ ^ e = 1)
    (hm : h ^ (p - 1) = 1) (heh : h ^ e = 1)
    (ha : ∀ z, a (z * κ τ) = red[p] (↑h : ℤ_[p]) * a z) :
    angleWord p h
      (SemidirectProduct.inl (fun z => ⟨0, a z, 0⟩) : W[half, Δ, T])
      (SemidirectProduct.inr τ) = SemidirectProduct.inl (fun z => ⟨0, a z, 0⟩) := by
  let ρ : T →* (Δ → R[p]) ≃ₗ[R[p]] (Δ → R[p]) :=
    characterRightTranslationAction.comp κ
  let E := Multiplicative (Δ → R[p]) ⋊[multiplicativeLinearAction ρ] T
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos 1).ne'⟩
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let axis : Multiplicative (Δ → R[p]) →* (Δ → Heisenberg half) :=
    { toFun := fun x z => ⟨0, x.toAdd z, 0⟩
      map_one' := rfl
      map_mul' x y := by
        funext z
        apply Heisenberg.ext
        · change 0 = 0 + 0
          rw [add_zero]
        · rfl
        · change 0 = 0 + 0 + half * (0 * y.toAdd z - x.toAdd z * 0)
          rw [zero_mul, mul_zero, sub_zero, mul_zero, add_zero, add_zero] }
  let g : E →ₜ* W[half, Δ, T] :=
    ⟨SemidirectProduct.map axis (MonoidHom.id T) (fun t => by
      apply MonoidHom.ext
      intro x
      funext z
      change (⟨0, x.toAdd (z * κ t), 0⟩ : Heisenberg half) =
        ⟨0, x.toAdd (t⁻¹ • z), 0⟩
      rw [hTranslate]), continuous_of_discreteTopology⟩
  let x : E := SemidirectProduct.inl (Multiplicative.ofAdd a)
  let t : E := SemidirectProduct.inr τ
  have hx : g x = SemidirectProduct.inl (fun z => ⟨0, a z, 0⟩) := rfl
  have ht : g t = SemidirectProduct.inr τ := rfl
  have hAngle : angleWord p h x t = x := by
    change angleWord p h (SemidirectProduct.inl (Multiplicative.ofAdd a) : E)
      (SemidirectProduct.inr τ) = _
    rw [angleWord_eq_weightedInertiaAverage p 1 ρ h τ a e he hpe heτ hm heh]
    apply congrArg (fun b : Δ → R[p] => (SemidirectProduct.inl (Multiplicative.ofAdd b) : E))
    have hinv : red[p] (↑h⁻¹ : ℤ_[p]) * red[p] (↑h : ℤ_[p]) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    let u := (isUnit_padic_natCast p e hpe).unit
    have hu : (↑u⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
      (congrArg ((↑u⁻¹ : ℤ_[p]) * ·) (isUnit_padic_natCast p e hpe).unit_spec.symm).trans
        (Units.inv_mul u)
    have hOrder : red[p] (↑u⁻¹ : ℤ_[p]) * (e : R[p]) = 1 := by
      rw [← map_natCast red[p], ← map_mul, hu, map_one]
    exact weightedInertiaAverage_eq_self ρ _ _ τ e _ a hinv hOrder (funext ha)
  rw [← hx, ← ht, ← map_angleWord, hAngle]

/-- In the tame cup lift, when the second wild generator maps to one, the actual wild
relator has central coordinate equal to the negative of the carry times the cyclotomic profile. -/
theorem wildRelator_cyclotomic_axis
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (σ τ : T) (h : ℤ_[p]ˣ) (a k : Δ → R[p]) (e : ℕ)
    (he : 0 < e) (hpe : ¬ p ∣ e) (heτ : τ ^ e = 1)
    (hm : h ^ (p - 1) = 1) (heh : h ^ e = 1) (hhalf : half + half = 1)
    (hσ : ∀ z, a (z * κ σ) = a z)
    (hτ : ∀ z, a (z * κ τ) = red[p] (↑h : ℤ_[p]) * a z) :
    wildRelator p h (⟨fun z => ⟨k z, 0, 0⟩, σ⟩ : W[half, Δ, T])
      (SemidirectProduct.inr τ) (SemidirectProduct.inl (fun z => ⟨0, a z, 0⟩)) 1 =
      SemidirectProduct.inl (fun z => ⟨0, 0, -(k z * a z)⟩) := by
  let x : W[half, Δ, T] := SemidirectProduct.inl (fun z => ⟨0, a z, 0⟩)
  let s : W[half, Δ, T] := ⟨fun z => ⟨k z, 0, 0⟩, σ⟩
  have hAngle : angleWord p h x (SemidirectProduct.inr τ) = x :=
    angleWord_cyclotomic_axis p κ hTranslate τ h a e he hpe heτ hm heh hτ
  have hConj : s * x * s⁻¹ =
      (SemidirectProduct.inl (fun z => ⟨0, a z, k z * a z⟩) : W[half, Δ, T]) := by
    apply SemidirectProduct.ext
    · funext z
      rw [permutationalWreathProduct_mul_left_apply, permutationalWreathProduct_mul_left_apply,
        permutationalWreathProduct_inv_left_apply, SemidirectProduct.mul_right,
        SemidirectProduct.right_inl, mul_one]
      change (⟨k z, 0, 0⟩ : Heisenberg half) * ⟨0, a (σ⁻¹ • z), 0⟩ *
          (⟨k (σ • (σ⁻¹ • z)), 0, 0⟩ : Heisenberg half)⁻¹ = ⟨0, a z, k z * a z⟩
      rw [← mul_smul, mul_inv_cancel, one_smul, hTranslate, hσ]
      have hcomm := Heisenberg.commutator_eq hhalf
        (⟨k z, 0, 0⟩ : Heisenberg half) (⟨0, a z, 0⟩ : Heisenberg half)
      have h := congrArg (· * (⟨0, a z, 0⟩ : Heisenberg half)) hcomm
      rw [mul_assoc (_ * _ * _) _ _, inv_mul_cancel, mul_one] at h
      simp only [zero_mul, sub_zero] at h
      rw [h]
      apply Heisenberg.ext
      · change 0 + 0 = 0
        rw [add_zero]
      · change 0 + a z = a z
        rw [zero_add]
      · change k z * a z + 0 + half * (0 * a z - 0 * 0) = k z * a z
        ring
    · change (σ * 1) * σ⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
  change wildRelator p h s (SemidirectProduct.inr τ) x 1 = _
  simp only [wildRelator, one_pow, one_mul, mul_one, inv_one, mul_inv_cancel, hAngle, hConj]
  change ((SemidirectProduct.inl (fun z => ⟨0, a z, k z * a z⟩) : W[half, Δ, T])⁻¹ *
    SemidirectProduct.inl (fun z => ⟨0, a z, 0⟩)) = _
  rw [← map_inv, ← map_mul]
  apply congrArg (SemidirectProduct.inl : (Δ → Heisenberg half) →* W[half, Δ, T])
  funext z
  apply Heisenberg.ext
  · change -0 + 0 = 0
    rw [neg_zero, add_zero]
  · change -a z + a z = 0
    rw [neg_add_cancel]
  · change -(k z * a z) + 0 + half * (-0 * a z - -a z * 0) = -(k z * a z)
    ring

omit [Finite Δ]

variable [Fintype Δ]

omit [Fact p.Prime] in
/-- The unramified carry contribution to the wild relator has weighted trace
equal to minus the cardinality of an inertia fiber times the cyclotomic coefficient. -/
theorem modelCharacterTrace_neg_unramifiedCarry_integral (Q : ℕ)
    {I : Type*} [Fintype I] {f : ℕ} (hf : 0 < f) (v : Δ ≃ I × Fin f)
    (χ : Δ →* (ZMod Q)ˣ) (b : ZMod Q) :
    modelCharacterTrace χ
      (fun z => -(unramifiedCarry f Q 1 (v z).2 * ((χ z : ZMod Q) * b))) =
        -(Fintype.card I : ZMod Q) * b := by
  have hcancel (z : Δ) :
      (↑(χ z)⁻¹ : ZMod Q) * -(unramifiedCarry f Q 1 (v z).2 * ((χ z : ZMod Q) * b)) =
        -(unramifiedCarry f Q 1 (v z).2 * b) := by
    let carry := unramifiedCarry f Q 1 (v z).2
    change (↑(χ z)⁻¹ : ZMod Q) * -(carry * ((χ z : ZMod Q) * b)) = -(carry * b)
    calc
      _ = -(((↑(χ z)⁻¹ : ZMod Q) * (χ z : ZMod Q)) * (carry * b)) := by ring
      _ = _ := by rw [Units.inv_mul, one_mul]
  change (∑ z : Δ, (↑(χ z)⁻¹ : ZMod Q) *
    -(unramifiedCarry f Q 1 (v z).2 * ((χ z : ZMod Q) * b))) = _
  simp only [hcancel]
  calc
    _ = ∑ x : I × Fin f, -(unramifiedCarry f Q 1 x.2 * b) :=
      Fintype.sum_equiv v _ _ (fun _ => rfl)
    _ = ∑ _ : I, ∑ i : Fin f, -(unramifiedCarry f Q 1 i * b) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    _ = _ := by
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul, sum_unramifiedCarry_one f Q hf,
        one_mul]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_neg, neg_mul]

omit [Fact p.Prime] in
/-- The prime coefficient specialization of the integral carry trace. -/
theorem modelCharacterTrace_neg_unramifiedCarry
    {I : Type*} [Fintype I] {f : ℕ} (hf : 0 < f) (v : Δ ≃ I × Fin f)
    (χ : Δ →* (R[p])ˣ) (b : R[p]) :
    modelCharacterTrace χ
      (fun z => -(unramifiedCarry f (p ^ 1) 1 (v z).2 * ((χ z : R[p]) * b))) =
        -(Fintype.card I : R[p]) * b :=
  modelCharacterTrace_neg_unramifiedCarry_integral (p ^ 1) hf v χ b

/-- The central trace of the wild relator on the unramified and cyclotomic determinant lift.
The trace is a unit multiple of the cyclotomic coefficient when the inertia degree is
prime to `p`. -/
theorem modelCharacterTrace_unramified_cyclotomic_wildRelator
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (σ τ : T) (χ : Δ →* ℤ_[p]ˣ) (b : R[p]) (e : ℕ)
    (he : 0 < e) (hpe : ¬ p ∣ e) (heτ : τ ^ e = 1)
    (hm : χ (κ τ) ^ (p - 1) = 1) (hhalf : half + half = 1) (hσ : χ (κ σ) = 1)
    {I : Type*} [Fintype I] {f : ℕ} (hf : 0 < f) (v : Δ ≃ I × Fin f) :
    let χR := (Units.map (red[p]).toMonoidHom).comp χ
    let r : W[half, Δ, T] := wildRelator p (χ (κ τ))
      ⟨fun z => ⟨unramifiedCarry f (p ^ 1) 1 (v z).2, 0, 0⟩, σ⟩
      (SemidirectProduct.inr τ)
      (SemidirectProduct.inl (fun z => ⟨0, (χR z : R[p]) * b, 0⟩)) 1
    modelCharacterTrace χR (fun z => (r.left z).central) = -(Fintype.card I : R[p]) * b := by
  let χR := (Units.map (red[p]).toMonoidHom).comp χ
  let a (z : Δ) : R[p] := (χR z : R[p]) * b
  have heh : χ (κ τ) ^ e = 1 := by
    rw [← map_pow, ← map_pow, heτ, map_one, map_one]
  have hσ' (z : Δ) : a (z * κ σ) = a z := by
    change red[p] (↑(χ (z * κ σ)) : ℤ_[p]) * b = red[p] (↑(χ z) : ℤ_[p]) * b
    rw [map_mul, hσ, mul_one]
  have hτ' (z : Δ) : a (z * κ τ) = red[p] (↑(χ (κ τ)) : ℤ_[p]) * a z := by
    change red[p] (↑(χ (z * κ τ)) : ℤ_[p]) * b =
      red[p] (↑(χ (κ τ)) : ℤ_[p]) * (red[p] (↑(χ z) : ℤ_[p]) * b)
    rw [map_mul χ, Units.val_mul, map_mul, mul_assoc, mul_left_comm]
  dsimp only
  rw [wildRelator_cyclotomic_axis p κ hTranslate σ τ (χ (κ τ)) a
    (fun z => unramifiedCarry f (p ^ 1) 1 (v z).2) e he hpe heτ hm heh hhalf hσ' hτ']
  exact modelCharacterTrace_neg_unramifiedCarry p hf v χR b

end JannsenWingberg


namespace JannsenWingberg.FiniteExtensionModel

open ClassFormation ProCGroups.WreathProducts

variable (p depth : ℕ) [Fact p.Prime]
variable {T Δ : Type*} [Group T] [Group Δ] [Finite T] [Finite Δ]
variable [MulAction T Δ] [TopologicalSpace T] [DiscreteTopology T]

local notation "R" => ZMod (p ^ depth)
local notation "W[" h "]" => PermutationalWreathProduct (Heisenberg h) Δ T

variable {half₀ : ZMod (p ^ depth)}
variable [TopologicalSpace (PermutationalWreathProduct (Heisenberg half₀) Δ T)]
  [IsTopologicalGroup (PermutationalWreathProduct (Heisenberg half₀) Δ T)]
  [CompactSpace (PermutationalWreathProduct (Heisenberg half₀) Δ T)]
  [T2Space (PermutationalWreathProduct (Heisenberg half₀) Δ T)]
  [TotallyDisconnectedSpace (PermutationalWreathProduct (Heisenberg half₀) Δ T)]

private theorem normalizedWord_cyclotomic_axis
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (τ : T) (stream : ℕ → ℤ_[p]) (χτ : Rˣ) (v : Δ → R)
    (hstream : ∀ j, PadicInt.toZModPow depth (stream j) = (↑χτ⁻¹ : R) ^ j)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e) (heτ : τ ^ e = 1)
    (hm : χτ ^ (p - 1) = 1) (heχ : χτ ^ e = 1)
    (hv : ∀ z, v (z * κ τ) = (χτ : R) * v z) :
    normalizedWord p stream
      (SemidirectProduct.inl (fun z => ⟨0, v z, 0⟩) : W[half₀])
      (SemidirectProduct.inr τ) 1 =
        SemidirectProduct.inl (fun z => ⟨0, v z, 0⟩) := by
  let ρ : T →* (Δ → R) ≃ₗ[R] (Δ → R) := characterRightTranslationAction.comp κ
  let E := Multiplicative (Δ → R) ⋊[multiplicativeLinearAction ρ] T
  let : NeZero (p ^ depth) := ⟨(pow_pos (Fact.out : p.Prime).pos depth).ne'⟩
  let : Finite E := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let axis : Multiplicative (Δ → R) →* (Δ → Heisenberg half₀) :=
    { toFun := fun x z => ⟨0, x.toAdd z, 0⟩
      map_one' := rfl
      map_mul' x y := by
        funext z
        apply Heisenberg.ext
        · change 0 = 0 + 0
          rw [add_zero]
        · rfl
        · change 0 = 0 + 0 + half₀ * (0 * y.toAdd z - x.toAdd z * 0)
          rw [zero_mul, mul_zero, sub_zero, mul_zero, add_zero, add_zero] }
  let F : E →ₜ* W[half₀] :=
    ⟨SemidirectProduct.map axis (MonoidHom.id T) (fun t => by
      apply MonoidHom.ext
      intro x
      funext z
      change (⟨0, x.toAdd (z * κ t), 0⟩ : Heisenberg half₀) =
        ⟨0, x.toAdd (t⁻¹ • z), 0⟩
      rw [hTranslate]), continuous_of_discreteTopology⟩
  let x : E := SemidirectProduct.inl (Multiplicative.ofAdd v)
  let t : E := SemidirectProduct.inr τ
  have hx : F x = SemidirectProduct.inl (fun z => ⟨0, v z, 0⟩) := rfl
  have ht : F t = SemidirectProduct.inr τ := rfl
  have hcm : (↑χτ⁻¹ : R) ^ (p - 1) = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, hm, inv_one, Units.val_one]
  have hce : (↑χτ⁻¹ : R) ^ e = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, heχ, inv_one, Units.val_one]
  let eu := isUnit_padic_natCast p e hpe
  have hOrder : PadicInt.toZModPow depth (↑eu.unit⁻¹ : ℤ_[p]) * (e : R) = 1 := by
    have hu : (↑eu.unit⁻¹ : ℤ_[p]) * (e : ℤ_[p]) = 1 :=
      (congrArg ((↑eu.unit⁻¹ : ℤ_[p]) * ·) eu.unit_spec.symm).trans (Units.inv_mul eu.unit)
    rw [← map_natCast (PadicInt.toZModPow depth), ← map_mul, hu, map_one]
  have hNorm : normalizedWord p stream x t 1 = x := by
    rw [normalizedWord_eq_weightedInertiaAverage p depth ρ stream τ v 1
      (↑χτ⁻¹ : R) hstream e he hpe heτ hcm hce, pow_one]
    apply congrArg (fun w : Δ → R => (SemidirectProduct.inl (Multiplicative.ofAdd w) : E))
    exact weightedInertiaAverage_eq_self ρ (↑χτ⁻¹ : R) (χτ : R) τ e _ v
      (Units.inv_mul χτ) hOrder (funext hv)
  rw [← hx, ← ht, ← map_normalizedWord, hNorm]

/-- The full relator on the unramified and cyclotomic determinant axes has
central coordinate minus the carry times the Frobenius-translated cyclotomic
profile. The original inverse-character stream and all parity choices remain. -/
theorem wildRelator_cyclotomic_axis
    (f n : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (σ τ : T) (χτ : Rˣ) (v k : Δ → R)
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) = (↑χτ⁻¹ : R) ^ j)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e) (heτ : τ ^ e = 1)
    (hm : χτ ^ (p - 1) = 1) (heχ : χτ ^ e = 1) (hhalf : half₀ + half₀ = 1)
    (hσ : ∀ z, v (z * κ σ) = PadicInt.toZModPow depth (g : ℤ_[p]) * v z)
    (hτ : ∀ z, v (z * κ τ) = (χτ : R) * v z) :
    wildRelator p f n depth g β a b
      (⟨fun z => ⟨k z, 0, 0⟩, σ⟩ : W[half₀]) (SemidirectProduct.inr τ)
      (fun i => if i = 0 then SemidirectProduct.inl (fun z => ⟨0, v z, 0⟩) else 1) =
        SemidirectProduct.inl
          (fun z => ⟨0, 0, -(k z * (PadicInt.toZModPow depth (g : ℤ_[p]) * v z))⟩) := by
  let : NeZero (p ^ depth) := ⟨(pow_pos (Fact.out : p.Prime).pos depth).ne'⟩
  let x : W[half₀] := SemidirectProduct.inl (fun z => ⟨0, v z, 0⟩)
  let s : W[half₀] := ⟨fun z => ⟨k z, 0, 0⟩, σ⟩
  let gv (z : Δ) := PadicInt.toZModPow depth (g : ℤ_[p]) * v z
  have hNorm : normalizedWord p
      (fun j => (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p])) x
      (SemidirectProduct.inr τ) 1 = x :=
    normalizedWord_cyclotomic_axis p depth κ hTranslate τ _ χτ v hβ
      e he hpe heτ hm heχ hτ
  have hxPower : x ^ (p ^ depth) = 1 := by
    rw [← map_pow]
    apply congrArg (SemidirectProduct.inl : (Δ → Heisenberg half₀) →* W[half₀])
    funext z
    rw [Pi.pow_apply, Pi.one_apply]
    exact Heisenberg.pow_eq_one_of_natCast_eq_zero _ (ZMod.natCast_self _)
  have hPower : padicPower p x (g : ℤ_[p]) =
      SemidirectProduct.inl (fun z => ⟨0, gv z, 0⟩) := by
    rw [padicPower, profinitePower_eq_pow_reduction _
      (pow_pos (Fact.out : p.Prime).pos depth) hxPower,
      zHatReduction_primeExponent_prime_pow, ← map_pow]
    apply congrArg (SemidirectProduct.inl : (Δ → Heisenberg half₀) →* W[half₀])
    funext z
    rw [Pi.pow_apply, Heisenberg.pow_eq]
    apply Heisenberg.ext
    · exact mul_zero _
    · change (PadicInt.toZModPow depth (g : ℤ_[p])).val * v z = gv z
      rw [ZMod.natCast_zmod_val]
    · exact mul_zero _
  have hConj : s * x * s⁻¹ =
      (SemidirectProduct.inl (fun z => ⟨0, gv z, k z * gv z⟩) : W[half₀]) := by
    apply SemidirectProduct.ext
    · funext z
      rw [permutationalWreathProduct_mul_left_apply, permutationalWreathProduct_mul_left_apply,
        permutationalWreathProduct_inv_left_apply, SemidirectProduct.mul_right,
        SemidirectProduct.right_inl, mul_one]
      change (⟨k z, 0, 0⟩ : Heisenberg half₀) * ⟨0, v (σ⁻¹ • z), 0⟩ *
          (⟨k (σ • (σ⁻¹ • z)), 0, 0⟩ : Heisenberg half₀)⁻¹ =
        ⟨0, gv z, k z * gv z⟩
      rw [← mul_smul, mul_inv_cancel, one_smul, hTranslate, hσ]
      have hcomm := Heisenberg.commutator_eq hhalf
        (⟨k z, 0, 0⟩ : Heisenberg half₀) (⟨0, gv z, 0⟩ : Heisenberg half₀)
      have h := congrArg (· * (⟨0, gv z, 0⟩ : Heisenberg half₀)) hcomm
      rw [mul_assoc (_ * _ * _) _ _, inv_mul_cancel, mul_one] at h
      simp only [zero_mul, sub_zero] at h
      rw [h]
      apply Heisenberg.ext
      · exact zero_add _
      · exact zero_add _
      · change k z * gv z + 0 + half₀ * (0 * gv z - 0 * 0) = k z * gv z
        ring
    · change (σ * 1) * σ⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
  have hComm (y : W[half₀]) :
      commutatorProduct n (fun i => if i = 0 then x else 1) y = 1 := by
    have h₁ (j : ℕ) : 2 * j + 1 ≠ 0 := Nat.succ_ne_zero _
    have h₂ (j : ℕ) : 2 * j + 2 ≠ 0 := Nat.succ_ne_zero _
    have h₃ (j : ℕ) : 2 * j + 3 ≠ 0 := Nat.succ_ne_zero _
    unfold commutatorProduct
    split_ifs <;>
      simp only [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_right (h₁ _), ite_eq_right (h₂ _),
        ite_eq_right (h₃ _), commutatorWord, inv_one, one_mul, mul_one, mul_inv_cancel,
        List.map_const', List.prod_replicate, one_pow]
  change wildRelator p f n depth g β a b s (SemidirectProduct.inr τ)
    (fun i => if i = 0 then x else 1) = _
  rw [wildRelator, ite_eq_left rfl, ite_eq_right (by decide : (1 : ℕ) ≠ 0), one_pow,
    hComm, mul_one, mul_one, hNorm, hPower, hConj, ← map_inv, ← map_mul]
  apply congrArg (SemidirectProduct.inl : (Δ → Heisenberg half₀) →* W[half₀])
  funext z
  apply Heisenberg.ext
  · change -0 + 0 = 0
    rw [neg_zero, add_zero]
  · change -gv z + gv z = 0
    exact neg_add_cancel _
  · change -(k z * gv z) + 0 + half₀ * (-0 * gv z - -gv z * 0) = -(k z * gv z)
    ring

variable [Fintype Δ]

/-- The weighted trace of the full scalar determinant relator includes the
original Frobenius unit. Its sign is the cup convention used by the actual
cocycle extension. -/
theorem modelCharacterTrace_unramified_cyclotomic_wildRelator
    (f n : ℕ) (g : ℤ_[p]ˣ)
    (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
    (κ : T →* Δ) (hTranslate : ∀ (t : T) (z : Δ), t⁻¹ • z = z * κ t)
    (σ τ : T) (χ : Δ →* Rˣ) (c : R)
    (hχσ : (χ (κ σ) : R) = PadicInt.toZModPow depth (g : ℤ_[p]))
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) = (↑(χ (κ τ))⁻¹ : R) ^ j)
    (e : ℕ) (he : 0 < e) (hpe : ¬ p ∣ e) (heτ : τ ^ e = 1)
    (hm : χ (κ τ) ^ (p - 1) = 1) (hhalf : half₀ + half₀ = 1)
    {I : Type*} [Fintype I] {m : ℕ} (hmpos : 0 < m) (v : Δ ≃ I × Fin m) :
    let r : W[half₀] := wildRelator p f n depth g β a b
      ⟨fun z => ⟨unramifiedCarry m (p ^ depth) 1 (v z).2, 0, 0⟩, σ⟩
      (SemidirectProduct.inr τ)
      (fun i => if i = 0 then
        SemidirectProduct.inl (fun z => ⟨0, (χ z : R) * c, 0⟩) else 1)
    modelCharacterTrace χ (fun z => (r.left z).central) =
      -(Fintype.card I : R) * (PadicInt.toZModPow depth (g : ℤ_[p]) * c) := by
  let u (z : Δ) : R := (χ z : R) * c
  have hσ (z : Δ) : u (z * κ σ) = PadicInt.toZModPow depth (g : ℤ_[p]) * u z := by
    change (χ (z * κ σ) : R) * c = _
    rw [map_mul, Units.val_mul, hχσ]
    ring
  have hτ (z : Δ) : u (z * κ τ) = (χ (κ τ) : R) * u z := by
    change (χ (z * κ τ) : R) * c = _
    rw [map_mul, Units.val_mul]
    ring
  have heχ : χ (κ τ) ^ e = 1 := by
    rw [← map_pow, ← map_pow, heτ, map_one, map_one]
  dsimp only
  rw [wildRelator_cyclotomic_axis p depth f n g β a b κ hTranslate σ τ
    (χ (κ τ)) u (fun z => unramifiedCarry m (p ^ depth) 1 (v z).2)
    hβ e he hpe heτ hm heχ hhalf hσ hτ]
  have hProfile (z : Δ) :
      -(unramifiedCarry m (p ^ depth) 1 (v z).2 *
        (PadicInt.toZModPow depth (g : ℤ_[p]) * u z)) =
      -(unramifiedCarry m (p ^ depth) 1 (v z).2 *
        ((χ z : R) * (PadicInt.toZModPow depth (g : ℤ_[p]) * c))) := by
    dsimp only [u]
    ring
  simp only [hProfile]
  exact modelCharacterTrace_neg_unramifiedCarry_integral (p ^ depth) hmpos v χ _

/-- Prime-to-`p` inertia and the original Frobenius unit make the full scalar
cup coefficient invertible at every cyclotomic depth. -/
theorem isUnit_unramified_cyclotomic_relatorTrace
    (g : ℤ_[p]ˣ) (e : ℕ) (he : ¬ p ∣ e) :
    IsUnit (-(e : R) * PadicInt.toZModPow depth (g : ℤ_[p])) := by
  have hE : IsUnit (e : R) := by
    simpa only [map_natCast] using
      (isUnit_padic_natCast p e he).map (PadicInt.toZModPow depth)
  have hG : IsUnit (PadicInt.toZModPow depth (g : ℤ_[p])) :=
    g.isUnit.map (PadicInt.toZModPow depth)
  exact hE.neg.mul hG

end JannsenWingberg.FiniteExtensionModel
