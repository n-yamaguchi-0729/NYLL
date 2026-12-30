/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.ExtendLift
public import Nyll.ModuliOfCurves.Comparison.Complex.ComponentPolynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import StacksFrontier.RingTheory.KrullDimension.IntegralExtension

/-!
# Paths on complex affine integral curves
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A] [IsDomain A]

/-- The entire space over the affine line is path connected, using
continuation off finitely many values and access to the special fibers. -/
theorem joined_of_finite [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A]
    [Module.Finite ℂ[X] A] [Module.IsTorsionFree ℂ[X] A] (x y : ComplexPoint A) :
    Joined x y := by
  obtain ⟨s, hs, hc⟩ := covering_off_finite (A := A)
  obtain ⟨u, hu, hx⟩ :=
    Sheets.joined_to_regular proper_coord.isClosedMap open_coord finite_coord hs hc x
  obtain ⟨v, hv, hy⟩ :=
    Sheets.joined_to_regular proper_coord.isClosedMap open_coord finite_coord hs hc y
  exact hx.trans ((joined_regular u hs hc hu v hv).trans hy.symm)

/-- An affine integral complex curve is path connected in the strong topology. -/
theorem joined_curve [Algebra.FiniteType ℂ A] (hd : ringKrullDim A = 1)
    (x y : ComplexPoint A) : Joined x y := by
  obtain ⟨n, f, hi, hf⟩ := exists_finite_inj_algHom_of_fg ℂ A
  have hn : n = 1 := by
    let R := MvPolynomial (Fin n) ℂ
    let : Algebra R A := f.toRingHom.toAlgebra
    have : Module.Finite R A := hf
    have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hi
    have h := (Algebra.IsIntegral.ringKrullDim_eq R A).trans hd
    dsimp only [R] at h
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin] at h
    exact_mod_cast h
  subst n
  let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  let g := f.comp e.toAlgHom
  let : Algebra ℂ[X] A := g.toRingHom.toAlgebra
  have : Module.Finite ℂ[X] A :=
    show g.toRingHom.Finite from RingHom.Finite.comp hf
      (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  have : IsScalarTower ℂ ℂ[X] A :=
    IsScalarTower.of_algebraMap_eq fun c => (g.commutes c).symm
  have : Module.IsTorsionFree ℂ[X] A :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (hi.comp e.injective)
  exact joined_of_finite x y

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
