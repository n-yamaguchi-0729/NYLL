/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.Multisection.Integrality
public import Nyll.SchemeTheory.Etale.Multisection.EtalePerturbation
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Ideal.GoingDown

/-!
# Finite étale multisections over an affine scheme

An étale scheme over the affine line whose restriction to a monic divisor
is finite and surjective over the base admits a finite étale multisection
over the base in positive characteristic. After changing the coordinate,
the map to the line is finite étale. Its image contains each fibre by
going down and going up. Pull back along the zero section.
-/

@[expose] public section

open Polynomial
open scoped TensorProduct

namespace Algebra.EtaleMultisection

universe u

variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

private lemma faithfullyFlat_polynomial [Algebra R[X] B] [IsScalarTower R R[X] B]
    [Module.Flat R[X] B] [Algebra.IsIntegral R[X] B]
    (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap R B))) :
    Module.FaithfullyFlat R[X] B := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro q
  obtain ⟨Q, hQ⟩ := hs (PrimeSpectrum.comap (algebraMap R R[X]) q)
  let p := q.asIdeal.under R
  have hp : Q.asIdeal.under R = p := congrArg PrimeSpectrum.asIdeal hQ
  have hle : Ideal.map (algebraMap R R[X]) p ≤ Q.asIdeal.under R[X] := by
    rw [Ideal.map_le_iff_le_comap, ← Ideal.under_def, Ideal.under_under, hp]
  have : (p.map (algebraMap R R[X])).IsPrime := by
    rw [Polynomial.algebraMap_eq]
    infer_instance
  obtain ⟨P, -, hP, hlo⟩ := Ideal.exists_ideal_le_liesOver_of_le Q.asIdeal hle
  have hPq : P.under R[X] ≤ q.asIdeal := by
    rw [← P.over_def (p.map (algebraMap R R[X]))]
    exact Ideal.map_comap_le
  obtain ⟨Q', -, hQ', he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime q.asIdeal P hPq
  exact ⟨⟨Q', hQ'⟩, PrimeSpectrum.ext he⟩

private lemma pullback_zero (y : B) (he : (aeval (R := R) y).toRingHom.Etale)
    (hi : (aeval (R := R) y).toRingHom.IsIntegral)
    (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap R B))) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E), Module.Finite R E ∧
      Etale R E ∧ Module.FaithfullyFlat R E ∧ Nonempty (B →ₐ[R] E) := by
  let ψ := aeval (R := R) y
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  have : Etale R[X] B := he
  have : Algebra.IsIntegral R[X] B := algebraMap_isIntegral_iff.mp hi
  have := faithfullyFlat_polynomial hs
  have : Module.Finite R[X] B := Algebra.IsIntegral.finite
  let := (evalRingHom (0 : R)).toAlgebra
  let E := R ⊗[R[X]] B
  let ι : B →ₐ[R[X]] E := TensorProduct.includeRight
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨{ __ := ι.toRingHom, commutes' := ?_ }⟩⟩
  intro r
  change ι (algebraMap R B r) = _
  rw [IsScalarTower.algebraMap_apply R R[X] B, ι.commutes,
    IsScalarTower.algebraMap_apply R[X] R E]
  exact congrArg (algebraMap R E) (eval_C (x := (0 : R)) (a := r))

variable [Algebra R[X] B] [IsScalarTower R R[X] B] [Etale R[X] B]

private lemma etale_coordinate (u : B) :
    (aeval (R := R) (algebraMap B (Localization.Away u)
      (algebraMap R[X] B X))).toRingHom.Etale := by
  let F := Localization.Away u
  have : Etale B F := Etale.of_isLocalizationAway u
  have h := Etale.comp R[X] B F
  have e : aeval (R := R) (algebraMap B F (algebraMap R[X] B X)) =
      IsScalarTower.toAlgHom R R[X] F := by
    apply Polynomial.algHom_ext
    rw [aeval_X, IsScalarTower.toAlgHom_apply, IsScalarTower.algebraMap_apply R[X] B F]
  rw [e]
  exact RingHom.etale_algebraMap.mpr h

/-- A finite étale surjection over the base mapping to the given étale
neighbourhood of a monic divisor, in characteristic `p`. -/
theorem exists_finite_etale_multisection [IsNoetherianRing R]
    {D : Type*} [CommRing D] [Algebra R D] [Algebra R[X] D] [IsScalarTower R R[X] D]
    [Module.Finite R D] (ε : B →ₐ[R[X]] D)
    (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap R D)))
    {f : R[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (hker : RingHom.ker ε.toRingHom = Ideal.span {algebraMap R[X] B f})
    {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E), Module.Finite R E ∧
      Etale R E ∧ Module.FaithfullyFlat R E ∧ Nonempty (B →ₐ[R] E) := by
  have := Module.Finite.of_restrictScalars_finite R R[X] D
  obtain ⟨u, hu, v, hi⟩ := exists_integral_parameter ε hf hd hker hp.pos
  let F := Localization.Away u
  have hunit : IsUnit (ε.toRingHom u) := by change IsUnit (ε u); rw [hu]; exact isUnit_one
  let g : F →+* D := IsLocalization.Away.lift u hunit
  have he : g.comp (algebraMap R F) = algebraMap R D := by
    ext r
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply R B F]
    exact (IsLocalization.Away.lift_eq u hunit _).trans ((ε.restrictScalars R).commutes r)
  have hs' : Function.Surjective (PrimeSpectrum.comap (algebraMap R F)) := by
    rw [← he, PrimeSpectrum.comap_comp] at hs
    exact Function.Surjective.of_comp hs
  obtain ⟨E, _, _, hE, hEt, hF, ⟨ι⟩⟩ :=
    pullback_zero _ (etale_sub_pow (etale_coordinate u) v hp hp0) hi hs'
  exact ⟨E, inferInstance, inferInstance, hE, hEt, hF, ⟨ι.comp (IsScalarTower.toAlgHom R B F)⟩⟩

end Algebra.EtaleMultisection
