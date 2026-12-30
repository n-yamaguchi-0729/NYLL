/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Lifting roots of a specialized minimal polynomial to an integral affine curve
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Polynomial

namespace Plane

/-- Extend a rational point across an integral algebra. The kernel condition
allows the first map to have relations, as in a plane projection of a curve. -/
theorem lift_integral {k R B : Type*} [Field k] [IsAlgClosed k] [CommRing R] [CommRing B]
    [Algebra k R] [Algebra k B] [Algebra R B] [IsScalarTower k R B]
    [Algebra.FiniteType k B] [Algebra.IsIntegral R B] (a : R →ₐ[k] k)
    (h : ∀ r : R, algebraMap R B r = 0 → a r = 0) :
    ∃ b : B →ₐ[k] k, ∀ r, b (algebraMap R B r) = a r := by
  let P := RingHom.ker a.toRingHom
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun c =>
    ⟨algebraMap k R c, a.commutes c⟩
  obtain ⟨Q, _, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B)
    (fun {r} hr => h r (Ideal.mem_bot.mp hr))
  have : Q.IsMaximal := Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q
    (R := R) (e.symm ▸ inferInstanceAs P.IsMaximal)
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k _
  let i : (B ⧸ Q) →ₐ[k] k := IsAlgClosed.lift
  let b := i.comp (Ideal.Quotient.mkₐ k Q)
  refine ⟨b, fun r => ?_⟩
  have hm : r - algebraMap k R (a r) ∈ P := by
    change a _ = 0
    rw [map_sub, a.commutes]
    exact sub_self _
  rw [← e] at hm
  have he : b (algebraMap R B (r - algebraMap k R (a r))) = 0 :=
    (congrArg i (Ideal.Quotient.eq_zero_iff_mem.mpr hm)).trans (map_zero i)
  rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply k R B, b.commutes] at he
  exact sub_eq_zero.mp he

variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
    [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A] [Module.IsTorsionFree ℂ[X] A]

/-- Every root of the minimal equation of a function on a curve occurs
on the corresponding fiber of a finite projection, even at a branch point. -/
theorem lift_root (b : A) {t w : ℂ}
    (hw : ((minpoly ℂ[X] b).map (evalRingHom t)).IsRoot w) :
    ∃ y : A →ₐ[ℂ] ℂ, y (algebraMap ℂ[X] A X) = t ∧ y b = w := by
  let f := aeval (R := ℂ[X]) b
  let : Algebra ℂ[X][X] A := f.toRingHom.toAlgebra
  have ht : IsScalarTower ℂ[X] ℂ[X][X] A :=
    IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have hC : IsScalarTower ℂ ℂ[X][X] A := IsScalarTower.to₁₃₄ ℂ ℂ[X] ℂ[X][X] A
  have : Algebra.IsIntegral ℂ[X][X] A := Algebra.IsIntegral.tower_top ℂ[X]
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.trans (S := ℂ[X])
    inferInstance inferInstance
  let a : ℂ[X][X] →ₐ[ℂ] ℂ :=
    (aeval w).comp (Polynomial.mapAlgHom (aeval t))
  have eq (p : ℂ[X][X]) : a p = (p.map (evalRingHom t)).eval w := by
    change aeval w (p.map (aeval t).toRingHom) = _
    rw [coe_aeval_eq_eval]
    rfl
  have hk (p : ℂ[X][X]) (hp : algebraMap ℂ[X][X] A p = 0) : a p = 0 := by
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral b)
      (show aeval b p = 0 from hp)
    rw [map_mul, eq, show ((minpoly ℂ[X] b).map (evalRingHom t)).eval w = 0 from hw, zero_mul]
  obtain ⟨y, hy⟩ := lift_integral (B := A) a hk
  refine ⟨y, ?_, ?_⟩
  · have h := hy (C X)
    change y (aeval b (C X)) = _ at h
    rw [aeval_C, eq, map_C, eval_C, coe_evalRingHom, eval_X] at h
    exact h
  · have h := hy X
    change y (aeval b X) = _ at h
    rw [aeval_X, eq, map_X, eval_X] at h
    exact h

end Plane

end Nyll.ModuliOfCurves.Comparison
