/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.RingHom.Unramified
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallyEtaleFormallySmooth
public import StacksFrontier.RingTheory.Smooth.NilpotentLiftQuotient

/-!
# Smoothness criteria from the differential of one element
-/

public section

open Polynomial TensorProduct
open scoped TensorProduct

/-- If the differential of `t` is a basis of the relative differentials of a formally smooth
algebra, evaluation at `t` is formally smooth and formally unramified. -/
theorem Algebra.FormallySmooth.formallySmooth_and_formallyUnramified_aeval_of_existsUnique_smul_D_eq
    {A : Type*} {S : Type*} [CommRing A] [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
    (t : S) (ht : ∀ ω : Ω[S⁄A], ∃! s : S, ω = s • KaehlerDifferential.D A S t) :
    (Polynomial.aeval t : A[X] →ₐ[A] S).toRingHom.FormallySmooth ∧
      (Polynomial.aeval t : A[X] →ₐ[A] S).toRingHom.FormallyUnramified := by
  let : Algebra A[X] S := (Polynomial.aeval t : A[X] →ₐ[A] S).toRingHom.toAlgebra
  have : IsScalarTower A A[X] S := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap A S a = (Polynomial.aeval t : A[X] →ₐ[A] S) (Polynomial.C a)
    exact (Polynomial.aeval_C t a).symm
  have hX : algebraMap A[X] S X = t := Polynomial.aeval_X (R := A) t
  let e : S ⊗[A[X]] Ω[A[X]⁄A] ≃ₗ[S] S :=
    ((KaehlerDifferential.polynomialEquiv A).baseChange A[X] S _ _).trans
      (AlgebraTensorModule.rid A[X] S S)
  have he : e ((1 : S) ⊗ₜ[A[X]] KaehlerDifferential.D A A[X] X) = 1 := by
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
      AlgebraTensorModule.rid_tmul,
      KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X, one_smul]
  let coefficients := LinearMap.toSpanSingleton S Ω[S⁄A] (KaehlerDifferential.D A S t)
  have hcoefficients : Function.Bijective coefficients :=
    (Function.bijective_iff_existsUnique coefficients).mpr fun ω => by
      obtain ⟨s, hs, unique⟩ := ht ω
      exact ⟨s, hs.symm, fun r hr => unique r hr.symm⟩
  have hcomp : (KaehlerDifferential.mapBaseChange A A[X] S).comp e.symm.toLinearMap =
      coefficients := by
    apply LinearMap.ext_ring
    have hgen : e.symm 1 = (1 : S) ⊗ₜ[A[X]] KaehlerDifferential.D A A[X] X :=
      e.injective ((e.apply_symm_apply 1).trans he.symm)
    change KaehlerDifferential.mapBaseChange A A[X] S (e.symm 1) =
      (1 : S) • KaehlerDifferential.D A S t
    rw [hgen, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, hX]
  have hmap : KaehlerDifferential.mapBaseChange A A[X] S = coefficients.comp e.toLinearMap := by
    apply LinearMap.ext
    intro z
    have hz := LinearMap.congr_fun hcomp (e z)
    change KaehlerDifferential.mapBaseChange A A[X] S (e.symm (e z)) = coefficients (e z) at hz
    rw [e.symm_apply_apply] at hz
    exact hz
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange A A[X] S) := by
    rw [hmap]
    exact hcoefficients.comp e.bijective
  have : Algebra.FormallyEtale A[X] S :=
    Algebra.FormallyEtale.of_formallySmooth_of_bijective_mapBaseChange hbij
  exact ⟨(inferInstance : Algebra.FormallySmooth A[X] S),
    (inferInstance : Algebra.FormallyUnramified A[X] S)⟩

/-- The polynomial evaluation criterion for an algebra structure given by a ring homomorphism. -/
theorem RingHom.formallySmooth_and_formallyUnramified_eval2RingHom_of_existsUnique_eq_smul_D
    {A S : Type} [CommRing A] [CommRing S] (i : A →+* S) (hi : i.FormallySmooth) (t : S)
    (hdt : letI : Algebra A S := i.toAlgebra;
      ∀ ω : KaehlerDifferential A S, ∃! s : S, ω = s • KaehlerDifferential.D A S t) :
    (Polynomial.eval₂RingHom i t).FormallySmooth ∧
      (Polynomial.eval₂RingHom i t).FormallyUnramified := by
  let : Algebra A S := i.toAlgebra
  have : Algebra.FormallySmooth A S := hi.toAlgebra
  have heval : (Polynomial.aeval t : A[X] →ₐ[A] S).toRingHom = Polynomial.eval₂RingHom i t :=
    RingHom.ext fun _ => rfl
  rw [← heval]
  exact Algebra.FormallySmooth.formallySmooth_and_formallyUnramified_aeval_of_existsUnique_smul_D_eq
    t hdt

/-- The quotient by an element whose differential is a basis remains formally smooth. -/
theorem Algebra.FormallySmooth.quotient_span_singleton_of_existsUnique_eq_smul_D
    {A : Type} [CommRing A] {S : Type} [CommRing S] [Algebra A S] [Algebra.FormallySmooth A S]
    (t : S) (hdt : ∀ ω : Ω[S⁄A], ∃! s : S, ω = s • KaehlerDifferential.D A S t) :
    Algebra.FormallySmooth A (S ⧸ Ideal.span ({t} : Set S)) := by
  let dt := KaehlerDifferential.D A S t
  let v := LinearMap.toSpanSingleton S Ω[S⁄A] dt
  have hbij : Function.Bijective v := (Function.bijective_iff_existsUnique v).mpr fun ω => by
    obtain ⟨s, hs, hu⟩ := hdt ω
    exact ⟨s, hs.symm, fun y hy => hu y hy.symm⟩
  let e : S ≃ₗ[S] Ω[S⁄A] := LinearEquiv.ofBijective v hbij
  have he : e.symm dt = 1 := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    exact (LinearMap.toSpanSingleton_apply_one S Ω[S⁄A] dt).symm
  let f : Fin 1 → S := fun _ => t
  have hf : Set.range f = ({t} : Set S) := Set.range_const
  rw [← hf]
  let Q := S ⧸ Ideal.span (Set.range f)
  let coefficient : Ω[S⁄A] →ₗ[S] Q := (Algebra.ofId S Q).toLinearMap.comp e.symm.toLinearMap
  refine Algebra.FormallySmooth.quotient_span_of_retraction (R := A) f
    (LinearMap.pi fun _ => coefficient.liftBaseChange Q) ?_
  intro i
  funext j
  have hji : j = i := Subsingleton.elim j i
  subst j
  rw [LinearMap.pi_apply, Pi.single_eq_same, LinearMap.liftBaseChange_one_tmul]
  change algebraMap S Q (e.symm dt) = 1
  rw [he, map_one]
