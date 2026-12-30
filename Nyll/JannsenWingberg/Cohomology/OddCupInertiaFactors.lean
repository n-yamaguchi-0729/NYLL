/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Artinian.Module
public import Nyll.JannsenWingberg.Cohomology.OddCupFixedInertiaField
public import Nyll.JannsenWingberg.Cohomology.OddCupInertiaGroupAlgebra
public import Nyll.JannsenWingberg.Cohomology.OddCupInertiaIdempotents

/-! # Central inertia factors and their two fixed-corner relations -/

public section

noncomputable section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

/-- The simple factors of the cyclic inertia ring give a complete central
family in the finite tame group ring. The twisted involution permutes this
family. On each fixed factor inertia satisfies one of the two relations
used in the odd regular block. -/
theorem exists_tameInertia_primePower_centralFactors {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {I G : Type*} [CommGroup I] [Finite I] [Group G] [Finite ((ZMod p)[I])]
    [IsArtinianRing ((ZMod p)[I])] [IsReduced ((ZMod p)[I])]
    [Fintype (MaximalSpectrum ((ZMod p)[I]))] (κ : I →* G) (t : I) (s : G) (f : ℕ)
    (hI : Subgroup.zpowers t = ⊤) (hGen : Subgroup.closure ({s, κ t} : Set G) = ⊤)
    (hConj : s * κ t * s⁻¹ = (κ t) ^ (p ^ f)) {k : ℕ} (ht : t ^ (2 ^ k) = 1)
    (η : G →* (ZMod p)ˣ) :
    let R := ZMod p
    let T := MaximalSpectrum (R[I])
    let g := MonoidAlgebra.of R G (κ t)
    let h : R := η (κ t)
    ∃ (j : T → R[G]) (σ : Equiv.Perm T), Function.Involutive σ ∧
      CompleteOrthogonalIdempotents j ∧
      (∀ m (x : R[G]), Commute (j m) x) ∧
      (∀ m, twistedGroupAlgebraStar η (j m) = j (σ m)) ∧
      ∀ m, σ m = m → g ^ 2 * j m = h • j m ∨ g ^ (p + 1) * j m = h • j m := by
  classical
  intro R T g h
  let B := R[I]
  let K (m : T) := B ⧸ m.asIdeal
  let (m : T) : Field (K m) := Ideal.Quotient.field m.asIdeal
  let E := IsArtinianRing.equivPi B
  let ι := MonoidAlgebra.mapDomainAlgHom R R κ
  let η₀ : I →* Rˣ := η.comp κ
  let i := MonoidAlgebra.of R I
  let l (m : T) := E.symm (Pi.single (M := K) m 1)
  let j (m : T) := ι (l m)
  let S₀ : B →+* B :=
    { toFun := twistedGroupAlgebraStar η₀
      map_zero' := map_zero (twistedGroupAlgebraStar η₀)
      map_one' := by
        rw [MonoidAlgebra.one_def, twistedGroupAlgebraStar_single, inv_one, map_one,
          Units.val_one, mul_one]
      map_add' := map_add (twistedGroupAlgebraStar η₀)
      map_mul' := fun x y => by rw [twistedGroupAlgebraStar_mul, mul_comm] }
  let S := RingEquiv.ofBijective S₀ (twistedGroupAlgebraStar_involutive η₀).bijective
  let S' := (E.toRingEquiv.symm.trans S).trans E.toRingEquiv
  have hSInv : Function.Involutive S := twistedGroupAlgebraStar_involutive η₀
  have hS'Inv : Function.Involutive S' := by
    intro y
    change E (S (E.symm (E (S (E.symm y))))) = y
    rw [E.symm_apply_apply, hSInv, E.apply_symm_apply]
  have hE (m : T) : E (l m) = Pi.single (M := K) m 1 := E.apply_symm_apply _
  have hLInj : Function.Injective l := by
    intro m n hm
    by_contra hn
    have he := congrFun ((hE m).symm.trans ((congrArg E hm).trans (hE n))) m
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hn] at he
    exact one_ne_zero he
  have hMap (x : B) : twistedGroupAlgebraStar η (ι x) = ι (S x) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single a b =>
      change twistedGroupAlgebraStar η (MonoidAlgebra.mapDomain κ (MonoidAlgebra.single a b)) =
        MonoidAlgebra.mapDomain κ (twistedGroupAlgebraStar η₀ (MonoidAlgebra.single a b))
      rw [MonoidAlgebra.mapDomain_single, twistedGroupAlgebraStar_single,
        twistedGroupAlgebraStar_single, MonoidAlgebra.mapDomain_single, map_inv]
      rfl
  have hL : CompleteOrthogonalIdempotents l :=
    (CompleteOrthogonalIdempotents.single K).map E.symm.toRingHom
  obtain ⟨σ, hPerm⟩ := exists_perm_coordinateIdempotents S'
  have hLS (m : T) : S (l m) = l (σ m) := by
    apply E.injective
    rw [hE]
    exact hPerm m
  have hInv : Function.Involutive σ := by
    intro m
    apply hLInj
    rw [← hLS (σ m), ← hLS m, hSInv]
  refine ⟨j, σ, hInv, hL.map ι.toRingHom, ?_, ?_, ?_⟩
  · intro m x
    exact tameInertia_idempotent_primePower_central κ t s f hI hGen hConj (l m) (hL.idem m) x
  · intro m
    change twistedGroupAlgebraStar η (ι (l m)) = ι (l (σ m))
    rw [hMap, hLS]
  intro m hm
  have hFixed := hPerm m
  rw [hm] at hFixed
  obtain ⟨A, hAInv, hA⟩ := exists_coordinateEquiv_of_fixedIdempotent S' hS'Inv m hFixed
  let q : B →ₐ[R] K m := Ideal.Quotient.mkₐ R m.asIdeal
  let : Finite (K m) := Finite.of_surjective q (Ideal.Quotient.mkₐ_surjective R m.asIdeal)
  let A' : K m ≃ₐ[R] K m :=
    AlgEquiv.ofCommutes A fun r => DFunLike.congr_fun
      (Subsingleton.elim (A.toRingHom.comp (algebraMap R (K m))) (algebraMap R (K m))) r
  let u : I →* (K m)ˣ := (Units.map q.toMonoidHom).comp i.toHomUnits
  let t₀ := u t
  let h₀ := Units.map (algebraMap R (K m)).toMonoidHom (η (κ t))
  have ht₀ : t₀ ^ (2 ^ k) = 1 := by
    change u t ^ (2 ^ k) = 1
    rw [← map_pow, ht, map_one]
  have hh₀ : h₀ ^ (p - 1) = 1 := by
    change (Units.map (algebraMap R (K m)).toMonoidHom (η (κ t))) ^ (p - 1) = 1
    rw [← map_pow, ZMod.units_pow_card_sub_one_eq_one, map_one]
  have hGen₀ : Algebra.adjoin R ({(t₀ : K m)} : Set (K m)) = ⊤ := by
    have hx : q (i t) = (t₀ : K m) := rfl
    rw [← hx, ← Set.image_singleton, Algebra.adjoin_image, cyclicGroupAlgebra_adjoin_eq_top t hI]
    rw [Algebra.map_top]
    apply top_unique
    intro x _
    exact Ideal.Quotient.mkₐ_surjective R m.asIdeal x
  have hSqA : A' ^ 2 = 1 := by
    ext x
    change A (A x) = x
    exact hAInv x
  have hBasis (a : I) : S (i a) = (η₀ a : R) • i a⁻¹ := by
    change twistedGroupAlgebraStar η₀ (MonoidAlgebra.single a 1) =
      (η₀ a : R) • MonoidAlgebra.single a⁻¹ 1
    rw [twistedGroupAlgebraStar_single, one_mul, MonoidAlgebra.smul_single', mul_one]
  have hAct : A' (t₀ : K m) = (h₀ : K m) * (↑t₀⁻¹ : K m) := by
    have he := hA (E (i t))
    change A (q (i t)) = E (S (E.symm (E (i t)))) m at he
    rw [E.symm_apply_apply, hBasis, IsArtinianRing.equivPi_apply] at he
    change A' (t₀ : K m) = _
    rw [show A' (t₀ : K m) = A (q (i t)) from rfl, he]
    change q ((η₀ t : R) • i t⁻¹) = _
    rw [map_smul, Algebra.smul_def]
    rfl
  have hPower : t₀ ^ 2 = h₀ ∨ t₀ ^ (p + 1) = h₀ := by
    by_cases hA₁ : A' = 1
    · left
      have ha : (t₀ : K m) = (h₀ : K m) * (↑t₀⁻¹ : K m) := by rwa [hA₁] at hAct
      apply Units.ext
      change (t₀ : K m) ^ 2 = (h₀ : K m)
      calc
        (t₀ : K m) ^ 2 = ((h₀ : K m) * (↑t₀⁻¹ : K m)) * (t₀ : K m) := by
          rw [pow_two]
          exact congrArg (· * (t₀ : K m)) ha
        _ = _ := by rw [mul_assoc, Units.inv_mul, mul_one]
    · exact Or.inr (fixedDyadicInertiaField_quadratic hp t₀ h₀ ht₀ hh₀ hGen₀ A'
        hSqA hA₁ hAct).2
  have hLocal (n : ℕ) (hn : t₀ ^ n = h₀) : g ^ n * j m = h • j m := by
    have hq : q (i t ^ n) = algebraMap R (K m) h := by
      rw [map_pow q]
      exact congrArg Units.val hn
    have hl : i t ^ n * l m = h • l m := by
      apply E.injective
      rw [Algebra.smul_def, map_mul, map_mul, hE]
      funext a
      by_cases ham : a = m
      · subst a
        simp only [Pi.mul_apply, Pi.single_eq_same, mul_one]
        change q (i t ^ n) = q (algebraMap R B h)
        rw [hq, q.commutes]
      · simp only [Pi.mul_apply, Pi.single_eq_of_ne ham, mul_zero]
    have hMapT : ι (i t) = g := MonoidAlgebra.mapDomain_single ..
    have he := congrArg ι hl
    rw [map_mul, map_pow, hMapT, map_smul] at he
    exact he
  exact hPower.imp (hLocal 2) (hLocal (p + 1))

/-- The original degree-one family is this same prime-power Frobenius decomposition. -/
theorem exists_tameInertia_centralFactors {p : ℕ} [Fact p.Prime] (hp : Odd p)
    {I G : Type*} [CommGroup I] [Finite I] [Group G] [Finite ((ZMod p)[I])]
    [IsArtinianRing ((ZMod p)[I])] [IsReduced ((ZMod p)[I])]
    [Fintype (MaximalSpectrum ((ZMod p)[I]))] (κ : I →* G) (t : I) (s : G)
    (hI : Subgroup.zpowers t = ⊤) (hGen : Subgroup.closure ({s, κ t} : Set G) = ⊤)
    (hConj : s * κ t * s⁻¹ = (κ t) ^ p) {k : ℕ} (ht : t ^ (2 ^ k) = 1)
    (η : G →* (ZMod p)ˣ) :
    let R := ZMod p
    let T := MaximalSpectrum (R[I])
    let g := MonoidAlgebra.of R G (κ t)
    let h : R := η (κ t)
    ∃ (j : T → R[G]) (σ : Equiv.Perm T), Function.Involutive σ ∧
      CompleteOrthogonalIdempotents j ∧
      (∀ m (x : R[G]), Commute (j m) x) ∧
      (∀ m, twistedGroupAlgebraStar η (j m) = j (σ m)) ∧
      ∀ m, σ m = m → g ^ 2 * j m = h • j m ∨ g ^ (p + 1) * j m = h • j m := by
  simpa only [pow_one] using
    exists_tameInertia_primePower_centralFactors hp κ t s 1 hI hGen
      (by simpa only [pow_one] using hConj) ht η

end JannsenWingberg
