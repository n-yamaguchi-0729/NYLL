/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.ModelCyclotomicMixedCup
public import Nyll.JannsenWingberg.Cohomology.ModelTameMixedStages
public import Nyll.JannsenWingberg.Lifting.CofinalRecognition
public import Nyll.GaloisCohomology.ProP.ContinuousH1CupProduct
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.WreathProducts

/-! # Mixed cups in the actual marked model coordinates -/

public section

noncomputable section

namespace JannsenWingberg.Model

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups ProCGroups.ProC ProCGroups.Presentations ProCGroups.WreathProducts
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj quotientProj_eq_one_iff)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (h : ℤ_[p]ˣ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier p))

local notation "T" => TamePresentation.Carrier p
local notation "Δ" => T ⧸ (J : Subgroup T)
local notation "X" => (markedPreimage (tameProjection p h) J : Subgroup (Carrier p h))
local notation "H" => ContinuousH1ZMod (p := p) (G := X)
local notation "R" => ZMod p

/-- The cyclotomic coordinate cups trivially with the actual regular slice of
the same marked character chart. The two characters are identified by their
evaluations, using the explicit Heisenberg lift of the model relator. -/
theorem markedCyclotomic_regularCup_eq_zero (hp : 2 < p) [Finite Δ]
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (χ : Δ →* ℤ_[p]ˣ)
    (hχσ : χ (quotientProj J (TamePresentation.sigma p)) = 1)
    (hχτ : χ (quotientProj J (TamePresentation.tau p)) = h) (hh : h ^ (p - 1) = 1)
    (u x₀ x₁ : X) (t₀ : T) (hu : u.val = tameSection p h t₀)
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (b : Δ → R) :
    continuousH1CupClassLifted (E.symm (0, 1, 0)) (E.symm (0, 0, b)) = 0 := by
  classical
  let : Fintype Δ := Fintype.ofFinite Δ
  let : DiscreteTopology Δ := inferInstance
  let q := quotientProj J
  let κ := ContinuousMonoidHom.id Δ
  let act : MulAction Δ Δ :=
    { smul := fun t z => z * t⁻¹
      one_smul := fun z => by
        change z * (1 : Δ)⁻¹ = z
        rw [inv_one, mul_one]
      mul_smul := fun t v z => by
        change z * (t * v)⁻¹ = (z * v⁻¹) * t⁻¹
        rw [mul_inv_rev, mul_assoc] }
  let : MulAction Δ Δ := act
  have hTranslate (t z : Δ) : @SMul.smul Δ Δ act.toSMul t⁻¹ z = z * κ t := by
    change z * (t⁻¹)⁻¹ = z * t
    rw [inv_inv]
  let C := ZMod.ringEquivCongr (pow_one p)
  let half := C.symm ((2 : R)⁻¹)
  have htwo : (2 : R) ≠ 0 := by
    intro hz
    exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff R p 2).mp hz))
  have hhalf : half + half = 1 := by
    apply C.injective
    rw [map_add, show C half = (2 : R)⁻¹ from C.apply_symm_apply _, map_one, ← two_mul]
    exact mul_inv_cancel₀ htwo
  let W := PermutationalWreathProduct (Heisenberg half) Δ Δ
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  let : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hX : X = ((κ.comp q).comp (tameProjection p h)).toMonoidHom.ker := by
    ext x
    change tameProjection p h x ∈ (J : Subgroup T) ↔ q (tameProjection p h x) = 1
    exact quotientProj_eq_one_iff.symm
  have hFaces := exists_cyclotomic_regular_characters_cup_eq_zero p (half := half)
    hp h hh hhalf q κ hTranslate χ hχσ hχτ 1 (fun δ => C.symm (b δ))
  dsimp only at hFaces
  rw [← hX] at hFaces
  obtain ⟨α, β, hTame, hZero, hOne, hCup⟩ := hFaces
  have hX₀ : x₀.val = tameSection p h 1 * generator p h .wildZero *
      (tameSection p h 1)⁻¹ := by
    simpa only [map_one, one_mul, inv_one, mul_one] using hx₀
  have hZeroValues : α (Additive.ofMul x₀) = 1 ∧ β (Additive.ofMul x₀) = 0 := by
    have hv := hZero 1 x₀ hX₀
    simpa only [map_one, Units.val_one, mul_one] using hv
  have hValues (δ : Δ) :
      α (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = 0 ∧
      β (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = b δ := by
    have hv : (MulAut.conjNormal (tameSection p h (s δ)) x₁).val =
        tameSection p h (s δ) * generator p h .wildOne * (tameSection p h (s δ))⁻¹ := by
      rw [MulAut.conjNormal_apply, hx₁]
    have hz := hOne (s δ) _ hv
    refine ⟨hz.1, ?_⟩
    exact hz.2.trans ((C.apply_symm_apply _).trans (congrArg b (hs δ)))
  have hα : E α = (0, 1, 0) := by
    rw [hEval]
    exact Prod.ext (hTame t₀ u hu).1
      (Prod.ext hZeroValues.1 (funext fun δ => (hValues δ).1))
  have hβ : E β = (0, 0, b) := by
    rw [hEval]
    exact Prod.ext (hTame t₀ u hu).2
      (Prod.ext hZeroValues.2 (funext fun δ => (hValues δ).2))
  rw [← hα, ← hβ, E.symm_apply_apply, E.symm_apply_apply]
  exact hCup

/-- The unramified coordinate cups trivially with the actual regular slice on
the same factorial preimage. The stage characters are identified with the
specified chart by their original marked evaluations. -/
theorem markedUnramified_regularCup_eq_zero
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : (J : Subgroup T) = TamePresentation.stageKernel p M m)
    (s : Δ → T) (hs : Function.RightInverse s (quotientProj J))
    (u x₀ x₁ : X) (E : H ≃ₗ[R] (R × R × (Δ → R)))
    (hu : u.val = tameSection p h (TamePresentation.sigma p ^ TamePresentation.frobeniusPeriod M m))
    (hx₀ : x₀.val = generator p h .wildZero) (hx₁ : x₁.val = generator p h .wildOne)
    (hEval : ∀ c, E c = (c (Additive.ofMul u), c (Additive.ofMul x₀),
      fun δ => c (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁))))
    (b : Δ → R) :
    continuousH1CupClassLifted (E.symm (1, 0, 0)) (E.symm (0, 0, b)) = 0 := by
  let j := QuotientGroup.quotientMulEquivOfEq hJ
  let bStage : TamePresentation.Stage p M m → R := fun z => b (j.symm z)
  have hProfile (δ : Δ) : bStage (TamePresentation.stageProjection p M m (s δ)) = b δ := by
    have hj : j (quotientProj J (s δ)) = TamePresentation.stageProjection p M m (s δ) :=
      QuotientGroup.quotientMulEquivOfEq_mk hJ (s δ)
    change b (j.symm (TamePresentation.stageProjection p M m (s δ))) = b δ
    rw [← hj, j.symm_apply_apply, hs δ]
  have hX : X =
      ((TamePresentation.stageProjection p M m).comp (tameProjection p h)).toMonoidHom.ker := by
    ext x
    change tameProjection p h x ∈ (J : Subgroup T) ↔
      TamePresentation.stageProjection p M m (tameProjection p h x) = 1
    rw [hJ]
    exact (QuotientGroup.eq_one_iff (N := TamePresentation.stageKernel p M m) _).symm
  have hFaces := exists_marked_tame_regular_cup_eq_zero_on_factorial_stage p hp h hM m bStage
  dsimp only at hFaces
  rw [← hX] at hFaces
  obtain ⟨α, β, hCup, hU, hZero, hOne⟩ := hFaces
  have hValues (δ : Δ) :
      α (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = 0 ∧
      β (Additive.ofMul (MulAut.conjNormal (tameSection p h (s δ)) x₁)) = b δ := by
    have hv : (MulAut.conjNormal (tameSection p h (s δ)) x₁).val =
        tameSection p h (s δ) * generator p h .wildOne * (tameSection p h (s δ))⁻¹ := by
      rw [MulAut.conjNormal_apply, hx₁]
    have hz := hOne (s δ) _ hv
    exact ⟨hz.1, hz.2.trans (hProfile δ)⟩
  have hα : E α = (1, 0, 0) := by
    rw [hEval]
    exact Prod.ext (hU u hu).1
      (Prod.ext (hZero x₀ hx₀).1 (funext fun δ => (hValues δ).1))
  have hβ : E β = (0, 0, b) := by
    rw [hEval]
    exact Prod.ext (hU u hu).2
      (Prod.ext (hZero x₀ hx₀).2 (funext fun δ => (hValues δ).2))
  rw [← hα, ← hβ, E.symm_apply_apply, E.symm_apply_apply]
  exact hCup

end JannsenWingberg.Model


namespace JannsenWingberg.FiniteExtensionModel

open ClassFieldTower.Cohomology ClassFieldTower.ProP
open ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup (quotientProj)

attribute [local instance] continuousH1ZModModule

variable (p : ℕ) [Fact p.Prime] (f n depth : ℕ) (hf : 0 < f)
variable (g : ℤ_[p]ˣ) (β : TamePresentation.Carrier (p ^ f) → ℤ_[p]ˣ) (a b : ℤ)
variable (J : OpenNormalSubgroup (TamePresentation.Carrier (p ^ f)))

local notation "T" => TamePresentation.Carrier (p ^ f)
local notation "Δ" => T ⧸ J.toSubgroup
local notation "R" => ZMod (p ^ depth)
local notation "π" => tameProjection p f n depth g β a b hf
local notation "X" => (markedPreimage (tameProjection p f n depth g β a b hf) J :
  Subgroup (Carrier p f n depth g β a b))
local notation "H" => ContinuousH1ZMod (p := p ^ depth) (G := X)

/-- The normalized unramified coordinate is orthogonal to every integral
regular profile in the supplied chart of the full model. The stage relation
and every evaluation remain those of the original tame projection. -/
theorem integral_markedUnramified_regularCup_eq_zero
    (hp : 2 < p) {M : ℕ} (hM : 0 < M) (m : ℕ)
    (hJ : J.toSubgroup = TamePresentation.stageKernel (p ^ f) M m)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (u : X) (x : Fin (n + 1) → X)
    (hu : u.val = tameSection p f n depth g β a b
      (TamePresentation.sigma (p ^ f) ^ TamePresentation.frobeniusPeriod M m))
    (hx : ∀ k, (x k).val = generator p f n depth g β a b (.inr k))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (A : Fin n → Δ → R) :
    continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (1, 0, 0)) (E.symm (0, 0, A)) = 0 := by
  let e := QuotientGroup.quotientMulEquivOfEq hJ
  let AStage : Fin n → TamePresentation.Stage (p ^ f) M m → R := fun k z => A k (e.symm z)
  have hProfile (k : Fin n) (δ : Δ) :
      AStage k (TamePresentation.stageProjection (p ^ f) M m (reps δ)) = A k δ := by
    have he : e (quotientProj J (reps δ)) =
        TamePresentation.stageProjection (p ^ f) M m (reps δ) :=
      QuotientGroup.quotientMulEquivOfEq_mk hJ (reps δ)
    change A k (e.symm (TamePresentation.stageProjection (p ^ f) M m (reps δ))) = A k δ
    rw [← he, e.symm_apply_apply, hReps δ]
  have hX : X = ((TamePresentation.stageProjection (p ^ f) M m).comp π).toMonoidHom.ker := by
    ext z
    change π z ∈ J.toSubgroup ↔ TamePresentation.stageProjection (p ^ f) M m (π z) = 1
    rw [hJ]
    exact (QuotientGroup.eq_one_iff
      (N := TamePresentation.stageKernel (p ^ f) M m) _).symm
  have hFaces := exists_integral_marked_tame_regular_cup_eq_zero_on_factorial_stage
    p f n depth hf g β a b hp hM m AStage
  dsimp only at hFaces
  rw [← hX] at hFaces
  obtain ⟨α, η, hCup, hU, hZero, hRegular⟩ := hFaces
  have hValues (k : Fin n) (δ : Δ) :
      α (Additive.ofMul (MulAut.conjNormal
        (tameSection p f n depth g β a b (reps δ)) (x k.succ))) = 0 ∧
      η (Additive.ofMul (MulAut.conjNormal
        (tameSection p f n depth g β a b (reps δ)) (x k.succ))) = A k δ := by
    have hv : (MulAut.conjNormal
        (tameSection p f n depth g β a b (reps δ)) (x k.succ)).val =
          tameSection p f n depth g β a b (reps δ) *
            generator p f n depth g β a b (.inr k.succ) *
              (tameSection p f n depth g β a b (reps δ))⁻¹ := by
      change tameSection p f n depth g β a b (reps δ) * (x k.succ).val *
        (tameSection p f n depth g β a b (reps δ))⁻¹ = _
      rw [hx]
    have hz := hRegular k (reps δ) _ hv
    exact ⟨hz.1, hz.2.trans (hProfile k δ)⟩
  have hα : E α = (1, 0, 0) := by
    rw [hEval]
    exact Prod.ext (hU u hu).1 (Prod.ext (hZero (x 0) (hx 0)).1
      (funext fun k => funext fun δ => (hValues k δ).1))
  have hη : E η = (0, 0, A) := by
    rw [hEval]
    exact Prod.ext (hU u hu).2 (Prod.ext (hZero (x 0) (hx 0)).2
      (funext fun k => funext fun δ => (hValues k δ).2))
  rw [← hα, ← hη, E.symm_apply_apply, E.symm_apply_apply]
  exact hCup


/-- The integral cyclotomic coordinate is orthogonal to every regular profile
in the same marked chart of the full presentation. The actual characters are
identified by their unchanged tame and wild evaluations. -/
theorem integral_markedCyclotomic_regularCup_eq_zero
    (hp : 2 < p)
    (reps : Δ → T) (hReps : Function.RightInverse reps (quotientProj J))
    (χ : Δ →* Rˣ)
    (hχσ : (χ (quotientProj J (TamePresentation.sigma (p ^ f))) : R) =
      PadicInt.toZModPow depth (g : ℤ_[p]))
    (hχτ : χ (quotientProj J (TamePresentation.tau (p ^ f))) ^ (p - 1) = 1)
    (hβ : ∀ j, PadicInt.toZModPow depth
      (β (TamePresentation.tau (p ^ f) ^ j) : ℤ_[p]) =
        (↑(χ (quotientProj J (TamePresentation.tau (p ^ f))))⁻¹ : R) ^ j)
    (u : X) (x : Fin (n + 1) → X) (t₀ : T)
    (hu : u.val = tameSection p f n depth g β a b t₀)
    (hx : ∀ k, (x k).val = generator p f n depth g β a b (.inr k))
    (E : H ≃ₗ[R] (R × R × (Fin n → Δ → R)))
    (hEval : ∀ z, E z = (z (Additive.ofMul u), z (Additive.ofMul (x 0)),
      fun i δ => z (Additive.ofMul
        (MulAut.conjNormal (tameSection p f n depth g β a b (reps δ)) (x i.succ)))))
    (A : Fin n → Δ → R) :
    continuousH1CupClassLifted (p := p ^ depth) (G := X)
      (E.symm (0, 1, 0)) (E.symm (0, 0, A)) = 0 := by
  classical
  let : NeZero (p ^ depth) := ⟨pow_ne_zero depth (Fact.out : p.Prime).ne_zero⟩
  let : Finite Δ := OpenNormalSubgroup.quotientFinite J
  let : DiscreteTopology Δ := inferInstance
  let q := quotientProj J
  let κ := ContinuousMonoidHom.id Δ
  let act : MulAction Δ Δ :=
    { smul := fun t z => z * t⁻¹
      one_smul := fun z => by
        change z * (1 : Δ)⁻¹ = z
        rw [inv_one, mul_one]
      mul_smul := fun t v z => by
        change z * (t * v)⁻¹ = (z * v⁻¹) * t⁻¹
        rw [mul_inv_rev, mul_assoc] }
  let : MulAction Δ Δ := act
  have hTranslate (t z : Δ) : @SMul.smul Δ Δ act.toSMul t⁻¹ z = z * κ t := by
    change z * (t⁻¹)⁻¹ = z * t
    rw [inv_inv]
  let half : R := (2 : R)⁻¹
  have hOdd : Odd (p ^ depth) :=
    ((Fact.out : p.Prime).odd_of_ne_two (Nat.ne_of_gt hp)).pow
  have hhalf : half + half = 1 := by
    change (2 : R)⁻¹ + (2 : R)⁻¹ = 1
    rw [← two_mul]
    exact ZMod.coe_mul_inv_eq_one 2 hOdd.coprime_two_left
  let W := ProCGroups.WreathProducts.PermutationalWreathProduct (Heisenberg half) Δ Δ
  let : TopologicalSpace W := ⊥
  let : DiscreteTopology W := ⟨rfl⟩
  let : Finite W := Finite.of_equiv _ SemidirectProduct.equivProd.symm
  have hX : X = ((κ.comp q).comp π).toMonoidHom.ker := by
    ext z
    change π z ∈ J.toSubgroup ↔ q (π z) = 1
    exact (ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff (U := J)).symm
  have hFaces := exists_cyclotomic_regular_characters_cup_eq_zero
    p f n depth hf g β a b (half := half) hp hhalf q κ hTranslate χ hχσ hχτ hβ 1 A
  dsimp only at hFaces
  rw [← hX] at hFaces
  obtain ⟨α, η, hTame, hScalar, hRegular, hCup⟩ := hFaces
  have hX₀ : (x 0).val = tameSection p f n depth g β a b 1 *
      generator p f n depth g β a b (.inr 0) *
        (tameSection p f n depth g β a b 1)⁻¹ := by
    simpa only [map_one, one_mul, inv_one, mul_one] using hx 0
  have hScalarValues : α (Additive.ofMul (x 0)) = 1 ∧ η (Additive.ofMul (x 0)) = 0 := by
    have hv := hScalar 1 (x 0) hX₀
    simpa only [map_one, Units.val_one, mul_one] using hv
  have hValues (k : Fin n) (δ : Δ) :
      α (Additive.ofMul (MulAut.conjNormal
        (tameSection p f n depth g β a b (reps δ)) (x k.succ))) = 0 ∧
      η (Additive.ofMul (MulAut.conjNormal
        (tameSection p f n depth g β a b (reps δ)) (x k.succ))) = A k δ := by
    have hv : (MulAut.conjNormal
        (tameSection p f n depth g β a b (reps δ)) (x k.succ)).val =
          tameSection p f n depth g β a b (reps δ) *
            generator p f n depth g β a b (.inr k.succ) *
              (tameSection p f n depth g β a b (reps δ))⁻¹ := by
      change tameSection p f n depth g β a b (reps δ) * (x k.succ).val *
        (tameSection p f n depth g β a b (reps δ))⁻¹ = _
      rw [hx]
    have hz := hRegular k (reps δ) _ hv
    exact ⟨hz.1, hz.2.trans (congrArg (A k) (hReps δ))⟩
  have hα : E α = (0, 1, 0) := by
    rw [hEval]
    exact Prod.ext (hTame t₀ u hu).1 (Prod.ext hScalarValues.1
      (funext fun k => funext fun δ => (hValues k δ).1))
  have hη : E η = (0, 0, A) := by
    rw [hEval]
    exact Prod.ext (hTame t₀ u hu).2 (Prod.ext hScalarValues.2
      (funext fun k => funext fun δ => (hValues k δ).2))
  rw [← hα, ← hη, E.symm_apply_apply, E.symm_apply_apply]
  exact hCup

end JannsenWingberg.FiniteExtensionModel
