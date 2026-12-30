/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic

/-! # Evaluating homogeneous coordinates in two charts -/

@[expose] public section

universe u

open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)
open MvPolynomial CategoryTheory HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.ProjSpace

theorem specMap_comp_awayInclusion_eq_of_forall_apply_ratio_mul_eq
    (R : Type u) [CommRing R] (n : ℕ) (B : Type u) [CommRing B] [Algebra R B]
    (a : Fin (n + 1) → B) (i j : Fin (n + 1)) (_hi : IsUnit (a i)) (hj : IsUnit (a j))
    (ψi : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) →ₐ[R] B)
    (ψj : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
        (MvPolynomial.X j : MvPolynomial (Fin (n + 1)) R) →ₐ[R] B)
    (hψi : ∀ l, ψi (ProjSpace.ratio R n i l) * a i = a l)
    (hψj : ∀ l, ψj (ProjSpace.ratio R n j l) * a j = a l) :
    Spec.map (CommRingCat.ofHom ψi.toRingHom) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X i)
          (X_mem_one R n i) one_pos =
      Spec.map (CommRingCat.ofHom ψj.toRingHom) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j)
          (X_mem_one R n j) one_pos := by
  let g := homogeneousSubmodule (Fin (n + 1)) R
  let x : MvPolynomial (Fin (n + 1)) R := X i * X j
  let ev := (MvPolynomial.aeval a : MvPolynomial (Fin (n + 1)) R →ₐ[R] B)
  have invert : IsUnit (ev.toRingHom x) := by
    change IsUnit (ev (X i * X j))
    rw [map_mul]
    simpa only [ev, MvPolynomial.aeval_X] using _hi.mul hj
  let lift : Localization.Away x →+* B := IsLocalization.Away.lift x invert
  have onPoly (P : MvPolynomial (Fin (n + 1)) R) :
      lift (algebraMap _ (Localization.Away x) P) = ev P :=
    IsLocalization.Away.lift_eq x invert P
  let point := lift.comp (algebraMap (Away g x) (Localization.Away x))
  have factor (k l : Fin (n + 1)) (hx : x = X k * X l)
      (φ : Away g (X k) →ₐ[R] B) (values : ∀ t, φ (ratio R n k t) * a k = a t) :
      φ.toRingHom = point.comp (awayMap g (X_mem_one R n l) hx) := by
    let restriction := awayMap g (X_mem_one R n l) hx
    have scalars (r : R) :
        point (restriction (algebraMap R (Away g (X k)) r)) = algebraMap R B r := by
      change point (awayMap g (X_mem_one R n l) hx
        (fromZeroRingHom g _ (grad0Equiv R n r))) = _
      rw [awayMap_fromZeroRingHom]
      exact (onPoly (C r)).trans (ev.commutes r)
    let θ : Away g (X k) →ₐ[R] B :=
      { point.comp restriction with commutes' := scalars }
    suffices φ = θ from congrArg AlgHom.toRingHom this
    apply AlgHom.ext_of_adjoin_eq_top (adjoin_range_ratio R n k)
    rintro _ ⟨t, rfl⟩
    have denom : IsUnit (a k * a l) := by
      have h : ev x = a k * a l := by
        rw [hx, map_mul]
        simp only [ev, MvPolynomial.aeval_X]
      exact h ▸ (show IsUnit (ev x) from invert)
    apply denom.mul_left_inj.mp
    rw [← mul_assoc, values]
    change a t * a l = lift (restriction (ratio R n k t)).val * (a k * a l)
    have eq : lift (algebraMap _ (Localization.Away x) x) = a k * a l := by
      rw [onPoly, hx, map_mul]
      simp only [ev, MvPolynomial.aeval_X]
    rw [← eq, ← map_mul]
    unfold restriction ratio
    rw [awayMap_mk, Away.val_mk]
    simp only [pow_one]
    rw [Localization.mk_eq_mk']
    erw [IsLocalization.mk'_spec, onPoly, map_mul]
    simp only [ev, MvPolynomial.aeval_X]
  rw [factor i j rfl ψi hψi, factor j i (mul_comm _ _) ψj hψj,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι g (X_mem_one R n i) one_pos (X_mem_one R n j)
      (rfl : x = X i * X j)]
  conv_rhs => rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  rw [
    Proj.SpecMap_awayMap_awayι g (X_mem_one R n j) one_pos (X_mem_one R n i)
      (show x = X j * X i from mul_comm _ _)]

end AlgebraicGeometry.ProjSpace
