/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Lifting.ModelScalarTarget
public import Nyll.JannsenWingberg.Cohomology.IntegralSquareCoefficients

/-! # Reduction of the two scalar lines in the concrete model target -/

public section

noncomputable section

namespace JannsenWingberg.Model

variable (p : ℕ)

local notation "R₂" => ZMod (p ^ 2)
local notation "R₁" => ZMod p

/-- The unramified, cyclotomic, and regular coordinates before reduction. -/
abbrev ScalarKernelCoordinates (Δ : Type*) :=
  Multiplicative R₂ × Multiplicative (ScalarRegularCoefficients p Δ)

/-- The same marked coordinates in the first layer. -/
abbrev ScalarFirstCoordinates (Δ : Type*) :=
  Multiplicative R₁ × Multiplicative (R₁ × (Δ → R₁))

/-- Reduce the two scalar lines and preserve the regular coordinate. -/
@[expose] def scalarCoordinateReduction (Δ : Type*) :
    ScalarKernelCoordinates p Δ →* ScalarFirstCoordinates p Δ :=
  let red := (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)).toAddMonoidHom
  let wild := (red.comp (AddMonoidHom.fst R₂ (Δ → R₁))).prod (AddMonoidHom.snd R₂ (Δ → R₁))
  red.toMultiplicative.prodMap wild.toMultiplicative

/-- The same coordinate reduction is surjective for every positive coefficient,
including the original prime-power coefficient. -/
theorem scalarCoordinateReduction_surjective_of_pos (Q : ℕ+) (I : Type*) :
    Function.Surjective (scalarCoordinateReduction (Q : ℕ) I) := by
  intro x
  obtain ⟨a, ha⟩ := integralSquareReduction_surjective Q x.1.toAdd
  obtain ⟨b, hb⟩ := integralSquareReduction_surjective Q x.2.toAdd.1
  refine ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd (b, x.2.toAdd.2)), ?_⟩
  apply Prod.ext
  · exact congrArg Multiplicative.ofAdd ha
  · apply Multiplicative.toAdd.injective
    exact Prod.ext hb rfl

/-- The coordinate reduction is surjective. -/
theorem scalarCoordinateReduction_surjective [Fact p.Prime] (Δ : Type*) :
    Function.Surjective (scalarCoordinateReduction p Δ) :=
  scalarCoordinateReduction_surjective_of_pos ⟨p, (Fact.out : p.Prime).pos⟩ Δ

private theorem exists_n_nsmul_of_scalarReduction_eq_zero (Q : ℕ+)
    (x : ZMod ((Q : ℕ) ^ 2)) (hx : integralSquareReduction Q x = 0) :
    ∃ y : ZMod ((Q : ℕ) ^ 2), (Q : ℕ) • y = x := by
  have hx' : x ∈ (integralSquareInclusion Q).range := by
    rw [← integralSquareReduction_ker Q]
    exact hx
  obtain ⟨a, rfl⟩ := hx'
  refine ⟨(a.val : ZMod ((Q : ℕ) ^ 2)), ?_⟩
  have h := integralSquareInclusion_natCast Q a.val
  rw [ZMod.natCast_zmod_val a] at h
  rw [nsmul_eq_mul, ← Nat.cast_mul]
  exact h.symm

/-- The kernel of the original coordinate reduction consists of powers of
the original positive coefficient, with every regular coordinate unchanged. -/
theorem scalarCoordinateReduction_kernel_powers_of_pos (Q : ℕ+) {I : Type*}
    (x : ScalarKernelCoordinates (Q : ℕ) I)
    (hx : scalarCoordinateReduction (Q : ℕ) I x = 1) :
    ∃ y : ScalarKernelCoordinates (Q : ℕ) I, y ^ (Q : ℕ) = x := by
  have h₁ := congrArg (fun v : ScalarFirstCoordinates (Q : ℕ) I => v.1.toAdd) hx
  have h₂ := congrArg (fun v : ScalarFirstCoordinates (Q : ℕ) I => v.2.toAdd.1) hx
  have hF : x.2.toAdd.2 = 0 :=
    congrArg (fun v : ScalarFirstCoordinates (Q : ℕ) I => v.2.toAdd.2) hx
  obtain ⟨a, ha⟩ := exists_n_nsmul_of_scalarReduction_eq_zero Q x.1.toAdd h₁
  obtain ⟨b, hb⟩ := exists_n_nsmul_of_scalarReduction_eq_zero Q x.2.toAdd.1 h₂
  refine ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd (b, 0)), ?_⟩
  apply Prod.ext
  · exact congrArg Multiplicative.ofAdd ha
  · apply Multiplicative.toAdd.injective
    exact Prod.ext hb ((nsmul_zero (Q : ℕ)).trans hF.symm)

/-- The kernel of the first-layer reduction consists of powers of exponent `p`. -/
theorem scalarCoordinateReduction_kernel_powers [Fact p.Prime] {Δ : Type*}
    (x : ScalarKernelCoordinates p Δ)
    (hx : scalarCoordinateReduction p Δ x = 1) :
    ∃ y : ScalarKernelCoordinates p Δ, y ^ p = x :=
  scalarCoordinateReduction_kernel_powers_of_pos ⟨p, (Fact.out : p.Prime).pos⟩ x hx

/-- The whole scalar kernel is killed by exponent `p²`. -/
theorem scalarKernelCoordinates_pow_primeSquare {Δ : Type*}
    (x : ScalarKernelCoordinates p Δ) : x ^ p ^ 2 = 1 := by
  apply Prod.ext
  · exact congrArg Multiplicative.ofAdd (ZModModule.char_nsmul_eq_zero (n := p ^ 2) x.1.toAdd)
  · apply Multiplicative.toAdd.injective
    apply Prod.ext
    · exact ZModModule.char_nsmul_eq_zero (n := p ^ 2) x.2.toAdd.1
    · funext i
      let a : R₁ := x.2.toAdd.2 i
      change p ^ 2 • a = 0
      have h : (p * p) • a = p • (p • a) := by rw [mul_nsmul]
      exact (congrArg (fun n : ℕ => n • a) (pow_two p)).trans
        (h.trans ((congrArg (p • ·)
          (ZModModule.char_nsmul_eq_zero (n := p) a)).trans (nsmul_zero p)))

variable {S Δ : Type*} [Group S] [Group Δ]

/-- The actual semidirect kernel with its supplied cyclic degree coordinate
satisfies the direct-lift conditions at the original positive coefficient.
The regular index is arbitrary; in the full model it is `Fin n × Δ`. -/
theorem scalarTargetReduction_properties_of_action (Q : ℕ+) (I : Type*)
    (q : S →* Δ)
    (α : S →* MulAut (Multiplicative (ScalarRegularCoefficients (Q : ℕ) I)))
    (hα : ∀ s, q s = 1 → α s = 1)
    (eC : Multiplicative (ZMod ((Q : ℕ) ^ 2)) ≃* q.ker) :
    let N := (q.comp (SemidirectProduct.rightHom :
      Multiplicative (ScalarRegularCoefficients (Q : ℕ) I) ⋊[α] S →* S)).ker
    let A := (semidirectKernelEquiv q α hα).trans
      (eC.symm.prodCongr (MulEquiv.refl _))
    let r := (scalarCoordinateReduction (Q : ℕ) I).comp A.toMonoidHom
    Function.Surjective r ∧ (∀ x y : N, Commute x y) ∧
      (∀ x : N, x ^ (Q : ℕ) ^ 2 = 1) ∧
      (∀ x : N, r x = 1 → ∃ y : N, y ^ (Q : ℕ) = x) := by
  intro N A r
  refine ⟨(scalarCoordinateReduction_surjective_of_pos Q I).comp A.surjective, ?_, ?_, ?_⟩
  · intro x y
    change x * y = y * x
    exact A.injective ((map_mul A _ _).trans ((mul_comm _ _).trans (map_mul A _ _).symm))
  · intro x
    apply A.injective
    exact (map_pow A _ _).trans ((scalarKernelCoordinates_pow_primeSquare (Q : ℕ) _).trans
      (map_one A).symm)
  · intro x hx
    have h : scalarCoordinateReduction (Q : ℕ) I (A x) = 1 := hx
    obtain ⟨y, hy⟩ := scalarCoordinateReduction_kernel_powers_of_pos Q (A x) h
    refine ⟨A.symm y, A.injective ?_⟩
    rw [map_pow, A.apply_symm_apply, hy]

variable [Fact p.Prime]

attribute [local instance] regularPrimeSquareModule

/-- Read the unramified scalar using the marked cyclic coordinate of the degree cover. -/
@[expose] def scalarTargetKernelCoordinates (q : S →* Δ) (β : Δ →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker) :
    (scalarRegularTargetProjection p q β).ker ≃* ScalarKernelCoordinates p Δ :=
  (scalarRegularKernelEquiv p q β).trans (eC.symm.prodCongr (MulEquiv.refl _))

/-- The reduction of the actual model scalar target kernel to its first layer. -/
@[expose] def scalarTargetReduction (q : S →* Δ) (β : Δ →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker) :
    (scalarRegularTargetProjection p q β).ker →* ScalarFirstCoordinates p Δ :=
  (scalarCoordinateReduction p Δ).comp (scalarTargetKernelCoordinates p q β eC).toMonoidHom

/-- The concrete target reduction meets the surjectivity, commutativity, exponent and
power-kernel conditions for the direct marked scalar lift. -/
theorem scalarTargetReduction_properties (q : S →* Δ) (β : Δ →* R₂ˣ)
    (eC : Multiplicative R₂ ≃* q.ker) :
    let N := (scalarRegularTargetProjection p q β).ker
    let r := scalarTargetReduction p q β eC
    Function.Surjective r ∧ (∀ x y : N, Commute x y) ∧
      (∀ x : N, x ^ p ^ 2 = 1) ∧ (∀ x : N, r x = 1 → ∃ y : N, y ^ p = x) := by
  exact scalarTargetReduction_properties_of_action ⟨p, (Fact.out : p.Prime).pos⟩ Δ q
    (multiplicativeLinearAction (A := ScalarRegularCoefficients p Δ) (scalarRegularAction p q β))
    (scalarRegularMulAction_eq_one p q β) eC

end JannsenWingberg.Model
