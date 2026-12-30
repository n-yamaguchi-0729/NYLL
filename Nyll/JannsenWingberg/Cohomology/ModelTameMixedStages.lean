/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelMixedCup
public import Nyll.JannsenWingberg.Cohomology.SplitStageDegreeRefinement
public import Nyll.JannsenWingberg.Cohomology.TameCupMarkedFaces
public import Nyll.JannsenWingberg.Cohomology.TameCupEvaluation

/-! # Unramified and regular mixed cups at factorial model stages -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.WreathProducts TamePresentation

variable (p : ℕ) [Fact p.Prime]

/-- The degree refinement constructs a marked unramified character with zero
cup against every prescribed regular profile on the actual factorial preimage.
Both characters have their evaluations fixed on the original model generators. -/
theorem exists_marked_tame_regular_cup_eq_zero_on_factorial_stage
    (hp : 2 < p) (h : ℤ_[p]ˣ) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (b : Stage p M m → ZMod p) :
    let X := ((stageProjection p M m).comp (tameProjection p h)).toMonoidHom.ker
    ∃ a c : ContinuousH1ZMod (p := p) (G := X),
      continuousH1CupClassLifted a c = 0 ∧
      (∀ u : X, u.val = tameSection p h (sigma p ^ frobeniusPeriod M m) →
        a (Additive.ofMul u) = 1 ∧ c (Additive.ofMul u) = 0) ∧
      (∀ x₀ : X, x₀.val = generator p h .wildZero →
        a (Additive.ofMul x₀) = 0 ∧ c (Additive.ofMul x₀) = 0) ∧
      ∀ (t : TamePresentation.Carrier p) (x₁ : X),
        x₁.val = tameSection p h t * generator p h .wildOne * (tameSection p h t)⁻¹ →
        a (Additive.ofMul x₁) = 0 ∧ c (Additive.ofMul x₁) = b (stageProjection p M m t) := by
  intro X
  have hprime : p.Prime := Fact.out
  let e := inertiaPeriod p M m
  let f := frobeniusPeriod M m
  let Δ := Stage p M m
  have he : 0 < e := inertiaPeriod_pos hprime.one_lt hM m
  have hf : 0 < f := frobeniusPeriod_pos hM m
  have hQ : 0 < p ^ 1 := pow_pos hprime.pos 1
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero (f * p ^ 1) := ⟨(Nat.mul_pos hf hQ).ne'⟩
  let : Finite Δ := stage_finite hprime.one_lt hM m
  let : DiscreteTopology Δ := inferInstance
  obtain ⟨hf', h', q, κ, v, _, hproj, hds, _, hshift⟩ :=
    exists_stage_degree_refinement hprime.one_lt hM hQ m
  let T := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hf' h']
    Multiplicative (ZMod (f * p ^ 1))
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : Finite T := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : MulAction T Δ :=
    { smul := fun t z => z * κ t⁻¹
      one_smul := fun z => by
        change z * κ 1⁻¹ = z
        rw [inv_one, map_one, mul_one]
      mul_smul := fun t u z => by
        change z * κ (t * u)⁻¹ = (z * κ u⁻¹) * κ t⁻¹
        rw [mul_inv_rev, map_mul, mul_assoc] }
  have hTranslate (t : T) (z : Δ) : t⁻¹ • z = z * κ t := by
    change z * κ (t⁻¹)⁻¹ = z * κ t
    rw [inv_inv]
  let d : T →* Multiplicative (ZMod (f * p ^ 1)) := SemidirectProduct.rightHom
  have hds' : d (q (sigma p)) = Multiplicative.ofAdd (1 : ZMod (f * p ^ 1)) := hds
  let i : Δ → Fin f := fun z => (v z).2
  have hi (t : T) (z : Δ) :
      i (t⁻¹ • z) = unramifiedShift f (p ^ 1) (d t).toAdd (i z) := by
    rw [hTranslate]
    exact hshift t z
  let C := ZMod.ringEquivCongr (pow_one p)
  let half := C.symm ((2 : ZMod p)⁻¹)
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp hz))
  have hhalf : half + half = 1 := by
    apply C.injective
    rw [map_add, show C half = (2 : ZMod p)⁻¹ from C.apply_symm_apply _, map_one, ← two_mul]
    exact mul_inv_cancel₀ htwo
  let W := PermutationalWreathProduct (Heisenberg half) Δ T
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  have hFaces := exists_tame_regular_characters_cup_eq_zero p (half := half)
    hp h q κ hTranslate d i hi (fun z => C.symm (b z)) hhalf
  rw [hproj] at hFaces
  obtain ⟨a, c, ha, hTame, hZero, hOne, hCup⟩ := hFaces
  have hπs (t : TamePresentation.Carrier p) :
      tameProjection p h (tameSection p h t) = t :=
    DFunLike.congr_fun (tameProjection_comp_tameSection p h) t
  have hCarryZero : unramifiedCarry f (p ^ 1) 0 (i 1) = 0 := by
    simp only [unramifiedCarry, ZMod.val_zero, cyclicCarry, Nat.add_zero,
      Nat.div_eq_of_lt (i 1).isLt, Nat.cast_zero]
  have hFirstZero (x : X) (hx : tameProjection p h x.val = 1) :
      a (Additive.ofMul x) = 0 := by
    rw [ha, hx, map_one, map_one, toAdd_one, hCarryZero, map_zero]
  refine ⟨a, c, hCup, ?_, ?_, ?_⟩
  · intro u hu
    have hdf : (d (q (tameProjection p h u.val))).toAdd = (f : ZMod (f * p ^ 1)) := by
      rw [hu, hπs, map_pow, map_pow, hds', toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    refine ⟨?_, hTame _ u hu⟩
    rw [ha, hdf, unramifiedCarry_frobenius_period p f hf (i 1), map_one]
  · intro x₀ hx₀
    have hX₀ : x₀.val = tameSection p h 1 * generator p h .wildZero *
        (tameSection p h 1)⁻¹ := by
      simpa only [map_one, one_mul, inv_one, mul_one] using hx₀
    refine ⟨hFirstZero x₀ ?_, hZero 1 x₀ hX₀⟩
    rw [hx₀, tameProjection_wildZero]
  · intro t x₁ hx₁
    refine ⟨hFirstZero x₁ ?_, ?_⟩
    · rw [hx₁, map_mul, map_mul, map_inv, hπs, tameProjection_wildOne,
        mul_one, mul_inv_cancel]
    · exact (hOne t x₁ hx₁).trans ((C.apply_symm_apply _).trans
        (congrArg b (DFunLike.congr_fun hproj t)))

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.WreathProducts TamePresentation

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)

/-- On every factorial tame stage of the full model, its normalized Frobenius
character has zero integral cup with each prescribed regular profile. All
wild generators and the same original Frobenius period are retained. -/
theorem exists_integral_marked_tame_regular_cup_eq_zero_on_factorial_stage
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (A : Fin n → Stage (p ^ f) M m → ZMod (p ^ depth)) :
    let X := ((stageProjection (p ^ f) M m).comp
      (tameProjection p f n depth g β a b hf)).toMonoidHom.ker
    ∃ α η : ContinuousH1ZMod (p := p ^ depth) (G := X),
      continuousH1CupClassLifted (p := p ^ depth) (G := X) α η = 0 ∧
      (∀ u : X, u.val = tameSection p f n depth g β a b
          (sigma (p ^ f) ^ frobeniusPeriod M m) →
        α (Additive.ofMul u) = 1 ∧ η (Additive.ofMul u) = 0) ∧
      (∀ x₀ : X, x₀.val = generator p f n depth g β a b (.inr 0) →
        α (Additive.ofMul x₀) = 0 ∧ η (Additive.ofMul x₀) = 0) ∧
      ∀ (k : Fin n) (t : TamePresentation.Carrier (p ^ f)) (x : X),
        x.val = tameSection p f n depth g β a b t *
          generator p f n depth g β a b (.inr k.succ) *
            (tameSection p f n depth g β a b t)⁻¹ →
        α (Additive.ofMul x) = 0 ∧
          η (Additive.ofMul x) = A k (stageProjection (p ^ f) M m t) := by
  intro X
  have hPrime : p.Prime := Fact.out
  have hq : 1 < p ^ f := Nat.one_lt_pow hf.ne' hPrime.one_lt
  let e := inertiaPeriod (p ^ f) M m
  let d₀ := frobeniusPeriod M m
  let Δ := Stage (p ^ f) M m
  have he : 0 < e := inertiaPeriod_pos hq hM m
  have hd₀ : 0 < d₀ := frobeniusPeriod_pos hM m
  have hQ : 0 < p ^ depth := pow_pos hPrime.pos depth
  let : NeZero (p ^ depth) := ⟨hQ.ne'⟩
  let : NeZero e := ⟨he.ne'⟩
  let : NeZero (d₀ * p ^ depth) := ⟨(Nat.mul_pos hd₀ hQ).ne'⟩
  let : Finite Δ := stage_finite hq hM m
  let : DiscreteTopology Δ := inferInstance
  obtain ⟨hd', h', q, κ, v, _, hproj, hds, _, hshift⟩ :=
    exists_stage_degree_refinement hq hM hQ m
  let T := Multiplicative (ZMod e) ⋊[finiteFrobeniusAction hd' h']
    Multiplicative (ZMod (d₀ * p ^ depth))
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : Finite T := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  let : MulAction T Δ :=
    { smul := fun t z => z * κ t⁻¹
      one_smul := fun z => by
        change z * κ 1⁻¹ = z
        rw [inv_one, map_one, mul_one]
      mul_smul := fun t u z => by
        change z * κ (t * u)⁻¹ = (z * κ u⁻¹) * κ t⁻¹
        rw [mul_inv_rev, map_mul, mul_assoc] }
  have hTranslate (t : T) (z : Δ) : t⁻¹ • z = z * κ t := by
    change z * κ (t⁻¹)⁻¹ = z * κ t
    rw [inv_inv]
  let d : T →* Multiplicative (ZMod (d₀ * p ^ depth)) := SemidirectProduct.rightHom
  let i : Δ → Fin d₀ := fun z => (v z).2
  have hi (t : T) (z : Δ) :
      i (t⁻¹ • z) = unramifiedShift d₀ (p ^ depth) (d t).toAdd (i z) := by
    rw [hTranslate]
    exact hshift t z
  let half : ZMod (p ^ depth) := (2 : ZMod (p ^ depth))⁻¹
  have hOdd : Odd (p ^ depth) := (hPrime.odd_of_ne_two (Nat.ne_of_gt hp)).pow
  have hhalf : half + half = 1 := by
    change (2 : ZMod (p ^ depth))⁻¹ + (2 : ZMod (p ^ depth))⁻¹ = 1
    rw [← two_mul]
    exact ZMod.coe_mul_inv_eq_one 2 hOdd.coprime_two_left
  let W := PermutationalWreathProduct (Heisenberg half) Δ T
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  let : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hFaces := exists_tame_regular_characters_cup_eq_zero p f n depth hf g β a b
    (half := half) hp q κ hTranslate d i hi A hhalf
  rw [hproj] at hFaces
  obtain ⟨α, η, hTame, hScalar, hRegular, hCup⟩ := hFaces
  refine ⟨α, η, hCup, ?_, ?_, ?_⟩
  · intro u hu
    have hValues := hTame (sigma (p ^ f) ^ d₀) u hu
    have hDegree : (d (q (sigma (p ^ f) ^ d₀))).toAdd =
        (d₀ : ZMod (d₀ * p ^ depth)) := by
      have hds' : d (q (sigma (p ^ f))) =
          Multiplicative.ofAdd (1 : ZMod (d₀ * p ^ depth)) := hds
      rw [map_pow, map_pow, hds', toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
    refine ⟨?_, hValues.2⟩
    rw [hValues.1, hDegree]
    simpa only [Nat.mul_one, Nat.cast_one] using
      Model.unramifiedCarry_natCast_mul (p ^ depth) d₀ 1 (i 1)
  · intro x₀ hx₀
    have hX₀ : x₀.val = tameSection p f n depth g β a b 1 *
        generator p f n depth g β a b (.inr 0) *
          (tameSection p f n depth g β a b 1)⁻¹ := by
      simpa only [map_one, one_mul, inv_one, mul_one] using hx₀
    exact hScalar 1 x₀ hX₀
  · intro k t x hx
    have hv := hRegular k t x hx
    exact ⟨hv.1, hv.2.trans (congrArg (A k) (DFunLike.congr_fun hproj t))⟩

end JannsenWingberg.FiniteExtensionModel
