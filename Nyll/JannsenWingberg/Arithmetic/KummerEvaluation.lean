/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Nyll.ProCGroups.ProP.ContinuousH1
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicCoordinates

/-! # Evaluation on the original Kummer cocycles -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.ProP
open ContinuousCohomology TopRep
open scoped ContRepresentation

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

section Evaluation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (X : TopRep.{u} ℤ G) (g : G)

private def evaluationCocycle : cocycles X 1 →+ X where
  toFun z := ((homogeneousCochains X).iCycles 1 z).val 1 g
  map_zero' := by rw [map_zero]; rfl
  map_add' z w := by
    change ((homogeneousCochains X).iCycles 1 (z + w)).val 1 g = _
    rw [map_add]
    rfl

private theorem evaluationCocycle_ker (hg : ∀ x : X, X.ρ g x = x) :
    (π X 1).hom.toLinearMap.toAddMonoidHom.ker ≤ (evaluationCocycle X g).ker := by
  intro z hz
  obtain ⟨w, hw⟩ := exists_boundary_of_π_eq_zero X 0 z hz
  let C := homogeneousCochains X
  have hw' := congrArg (fun v : C.X 1 => v.val 1 g) hw
  change ((C.d 0 1) w).val 1 g = (C.iCycles 1 z).val 1 g at hw'
  rw [congrArg (fun f => f 1 g) (homogeneousCochains.d_apply X 0 w)] at hw'
  change w.val g - w.val 1 = (C.iCycles 1 z).val 1 g at hw'
  have hfix := congrArg (fun f => f g) (w.property g)
  change X.ρ g (w.val (g⁻¹ * g)) = w.val g at hfix
  rw [inv_mul_cancel, hg] at hfix
  change (C.iCycles 1 z).val 1 g = 0
  rw [← hw', ← hfix, sub_self]

/-- Evaluation of an actual continuous degree-one class at an element whose
coefficient action is trivial. -/
def cohomologyOneEvaluation (hg : ∀ x : X, X.ρ g x = x) :
    continuousCohomology 1 X →+ X :=
  (π X 1).hom.toLinearMap.toAddMonoidHom.liftOfSurjective (π_surjective X 1)
    ⟨evaluationCocycle X g, evaluationCocycle_ker X g hg⟩

/-- Class evaluation agrees with the original crossed homomorphism. -/
theorem cohomologyOneEvaluation_π (hg : ∀ x : X, X.ρ g x = x) (z : cocycles X 1) :
    cohomologyOneEvaluation X g hg (π X 1 z) = (crossedHomOfCocycle X z).toFun g := by
  let q := (π X 1).hom.toLinearMap.toAddMonoidHom
  have h : (cohomologyOneEvaluation X g hg).comp q = evaluationCocycle X g :=
    q.liftOfRightInverse_comp (Function.surjInv (π_surjective X 1))
      (Function.rightInverse_surjInv (π_surjective X 1))
      ⟨evaluationCocycle X g, evaluationCocycle_ker X g hg⟩
  exact DFunLike.congr_fun h z

end Evaluation

variable (K : Type u) [Field K]

local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Mu[" n "]" => separableMuTopRep K n
local notation "UnitsRep" => galoisUnitsRep K Ω

/-- The evaluation of a Kummer class uses the original action on a specified
root of the base unit. -/
theorem kummerEvaluation_root_value (n : ℕ+) (hn : ((n : ℕ) : K) ≠ 0)
    (g : Absolute) (hg : ∀ x : Mu[n], (Mu[n]).ρ g x = x)
    (a : Kˣ) (β : UnitsRep) (hβ : (n : ℕ) • β = baseUnitValue K a) :
    (cohomologyOneEvaluation (Mu[n]) g hg (separableKummerH1Class K n hn a)).val =
      (UnitsRep).ρ g β - β := by
  rw [separableKummerH1Class_eq_root K n hn a β hβ,
    cohomologyOneEvaluation_π, crossedHomOfCocycle_toCocycle]
  rfl

/-- Evaluation on the original Kummer cohomology written in the coordinate
of the chosen primitive root. -/
@[expose] def kummerEvaluationFunctional (n : ℕ) [NeZero n] {ζ : Ω} (hζ : IsPrimitiveRoot ζ n)
    (g : Absolute) (hg : ∀ x : Mu[n], (Mu[n]).ρ g x = x) :
    continuousCohomology 1 (Mu[n]) →+ ZMod n :=
  (separableMuCoordinates K n hζ).symm.toAddMonoidHom.comp
    (cohomologyOneEvaluation (Mu[n]) g hg)

/-- The residue-valued functional applies the inverse primitive-root coordinate
to the original coefficient value. -/
theorem kummerEvaluationFunctional_apply (n : ℕ) [NeZero n] {ζ : Ω}
    (hζ : IsPrimitiveRoot ζ n) (g : Absolute) (hg : ∀ x : Mu[n], (Mu[n]).ρ g x = x)
    (y : continuousCohomology 1 (Mu[n])) :
    kummerEvaluationFunctional K n hζ g hg y =
      (separableMuCoordinates K n hζ).symm (cohomologyOneEvaluation (Mu[n]) g hg y) := rfl

/-- When the base field contains a primitive p-th root, evaluation at an
element with a normalized mod-p character is onto at exponent p², provided
that element acts trivially on the p²-th roots. -/
theorem surjective_kummerEvaluationFunctional_primeSquare [CharZero K]
    (p : ℕ) [Fact p.Prime] {ζ₁ : K} (hζ₁ : IsPrimitiveRoot ζ₁ p)
    {ζ₂ : Ω} (hζ₂ : IsPrimitiveRoot ζ₂ (p ^ 2))
    (g : Absolute) (hg : ∀ x : Mu[p ^ 2], (Mu[p ^ 2]).ρ g x = x)
    (ν : ContinuousH1ZMod (p := p) (G := Absolute)) (hν : ν (Additive.ofMul g) = 1) :
    Function.Surjective (kummerEvaluationFunctional K (p ^ 2) hζ₂ g hg) := by
  have hp := (Fact.out : p.Prime)
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hp₂K : ((p ^ 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  let n₁ : ℕ+ := ⟨p, hp.pos⟩
  let n₂ : ℕ+ := ⟨p ^ 2, pow_pos hp.pos _⟩
  let hζ₁Ω := hζ₁.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  let e₁ := separableMuCoordinates K p hζ₁Ω
  have htriv (s : Absolute) (x : Mu[p]) : (Mu[p]).ρ s x = x := by
    obtain ⟨r, rfl⟩ := e₁.surjective x
    have hfix : s (algebraMap K Ω ζ₁) = algebraMap K Ω ζ₁ ^ ((1 : ZMod p).val) := by
      rw [ZMod.val_one'' hp.ne_one, pow_one]
      exact s.commutes ζ₁
    have h := separableMuCoordinates_equivariant K p hζ₁Ω s 1 hfix r
    rw [one_smul] at h
    exact h.symm
  let c₁ : CrossedHom (Mu[p]) :=
    { toFun := fun s => e₁ (ν (Additive.ofMul s))
      continuous_toFun := (continuous_of_discreteTopology : Continuous e₁).comp ν.continuous_toFun
      map_mul := fun s t => by
        rw [htriv s]
        exact (congrArg e₁ (map_add ν (Additive.ofMul s) (Additive.ofMul t))).trans
          (map_add e₁ _ _) }
  let y₁ := π (Mu[p]) 1 c₁.toCocycle
  let eval₁ := cohomologyOneEvaluation (Mu[p]) g (htriv g)
  have hy₁ : eval₁ y₁ = e₁ 1 := by
    change cohomologyOneEvaluation (Mu[p]) g (htriv g) (π (Mu[p]) 1 c₁.toCocycle) = _
    rw [cohomologyOneEvaluation_π, crossedHomOfCocycle_toCocycle]
    exact congrArg e₁ hν
  obtain ⟨b, hb⟩ := (separableMuH1EquivPowerClasses K n₁ hpK).surjective
    (Multiplicative.ofAdd y₁)
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective b
  have hκ₁ : separableKummerH1Class K n₁ hpK a = y₁ := congrArg Multiplicative.toAdd hb
  obtain ⟨β, hβ⟩ := separableUnits_nsmul_surjective K n₂ hp₂K (baseUnitValue K a)
  have hβ₁ : p • (p • β) = baseUnitValue K a := by
    rw [← mul_nsmul, ← pow_two]
    exact hβ
  let y₂ : continuousCohomology 1 (Mu[p ^ 2]) :=
    separableKummerH1Class K n₂ hp₂K a
  let eval₂ := cohomologyOneEvaluation (Mu[p ^ 2]) g hg
  have hUpper := kummerEvaluation_root_value K n₂ hp₂K g hg a β hβ
  have hLower := kummerEvaluation_root_value K n₁ hpK g (htriv g) a (p • β) hβ₁
  have hNonzero : p • eval₂ y₂ ≠ 0 := by
    intro hz
    have hz' : p • (eval₂ y₂).val = 0 := congrArg Subtype.val hz
    have hLowerZero : (eval₁ y₁).val = 0 := calc
      (eval₁ y₁).val = (UnitsRep).ρ g (p • β) - p • β := by
        rw [← hκ₁]
        exact hLower
      _ = p • ((UnitsRep).ρ g β - β) := by rw [map_nsmul, nsmul_sub]
      _ = 0 := by
        change p • (eval₂ y₂).val = 0 at hz'
        exact (congrArg (fun v : UnitsRep => p • v) hUpper).symm.trans hz'
    have hy₀ : eval₁ y₁ = 0 := Subtype.ext hLowerZero
    exact one_ne_zero (e₁.injective (hy₁.symm.trans (hy₀.trans (map_zero e₁).symm)))
  let e₂ := separableMuCoordinates K (p ^ 2) hζ₂
  let ℓ := kummerEvaluationFunctional K (p ^ 2) hζ₂ g hg
  let z := ℓ y₂
  have hz : p • z ≠ 0 := by
    intro hz₀
    apply hNonzero
    apply e₂.symm.injective
    rw [map_nsmul, map_zero]
    exact hz₀
  have hcast : (z.val : ZMod (p ^ 2)) = z := ZMod.natCast_zmod_val z
  have hUnit : IsUnit z := by
    rw [← hcast]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < (2 : ℕ))).mpr
    rintro ⟨k, hk⟩
    apply hz
    rw [← hcast, hk, nsmul_eq_mul, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
      ← pow_two, ZMod.natCast_self, zero_mul]
  obtain ⟨u, hu⟩ := hUnit
  intro r
  refine ⟨(r * ↑u⁻¹).val • y₂, ?_⟩
  change ℓ ((r * ↑u⁻¹).val • y₂) = r
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
  change (r * ↑u⁻¹) * z = r
  rw [← hu, mul_assoc, Units.inv_mul, mul_one]

end

end JannsenWingberg.Arithmetic
