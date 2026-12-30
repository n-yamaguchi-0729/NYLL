/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Divisors.Norm.PullbackPushforwardAlongEqSum
public import Nyll.AlgebraicCurves.Divisors.Correspondences.CorrespondenceActions
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.FinrankAlongComp

import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongSurjective
import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardPullbackFinite
import StacksCore.FieldTheory.Galois.Basic

/-!
# Enumerating the Galois trace of a divisor

The given maps are automorphisms over the source field. Their number saturates
the degree bound, so they enumerate the Galois group. Reindex the trace by
that enumeration.
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_pullbackAlong_pushforwardAlong_eq_sum_ofAlgAut_smul_of_forall_comp_eq

open AlgebraicCurve
open scoped TensorProduct

namespace Ws45
namespace PullPushGal

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem finiteAlong_id : FiniteAlong K (AlgHom.id K F') :=
  finiteAlong_of_surjective (AlgHom.id K F') Function.surjective_id

theorem finiteAlong_algEquiv (σ : F' ≃ₐ[K] F') : FiniteAlong K (σ : F' →ₐ[K] F') :=
  finiteAlong_of_surjective _ σ.surjective

theorem isIntegral_id : (AlgHom.id K F').toRingHom.IsIntegral :=
  (show (AlgHom.id K F').toRingHom.Finite from finiteAlong_id).to_isIntegral

theorem isIntegral_algEquiv (σ : F' ≃ₐ[K] F') : ((σ : F' →ₐ[K] F') : F' →ₐ[K]
  F').toRingHom.IsIntegral :=
  (show (σ : F' →ₐ[K] F').toRingHom.Finite from finiteAlong_algEquiv σ).to_isIntegral

theorem finrankAlong_algEquiv (σ : F' ≃ₐ[K] F') : finrankAlong K (σ : F' →ₐ[K] F') = 1 := by
  let : Algebra F' F' := algebraAlong (σ : F' →ₐ[K] F')
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (show Function.Bijective (algebraMap F' F') from σ.bijective)

theorem restrictAlong_id (h : (AlgHom.id K F').toRingHom.IsIntegral) (w : Place K F') :
    w.restrictAlong (AlgHom.id K F') h = w :=
  Place.ext (SetLike.ext fun _ => Iff.rfl)

theorem inertiaDegAlong_id (h : (AlgHom.id K F').toRingHom.IsIntegral) (w : Place K F') :
    Place.inertiaDegAlong (AlgHom.id K F') h w = 1 := by
  let : Algebra F' F' := algebraAlong (AlgHom.id K F')
  have : IsScalarTower K F' F' := isScalarTower_along (AlgHom.id K F')
  have : Algebra.IsIntegral F' F' := isIntegral_along _ h
  change Module.finrank (w.restrict F').ResidueField w.ResidueField = 1
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(algebraMap (w.restrict F').ResidueField w.ResidueField).injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
  refine ⟨IsLocalRing.residue _ ⟨(x : F'), x.property⟩, ?_⟩
  rw [Place.algebraMap_residueField_eq, Place.restrictResidueMap_residue]
  rfl

theorem pushforwardAlong_id [HasPrincipalDivisors K F'] (h : (AlgHom.id K F').toRingHom.IsIntegral)
    (D : Divisor K F') :
    Divisor.pushforwardAlong (AlgHom.id K F') h D = D := by
  rw [← Finsupp.sum_single D, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Divisor.pushforwardAlong_single, restrictAlong_id, inertiaDegAlong_id, Nat.cast_one, mul_one]

end Ws45.PullPushGal

end Divisor_pullbackAlong_pushforwardAlong_eq_sum_ofAlgAut_smul_of_forall_comp_eq
end AlgebraicCurves.Divisors.Proofs

namespace AlgebraicCurve.Divisor

theorem pullbackAlong_pushforwardAlong_eq_sum_ofAlgAut_smul_of_forall_comp_eq
    {K F F' : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [CharZero K]
    [AlgebraicCurve.HasPrincipalDivisors K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : AlgebraicCurve.FiniteAlong K φ)
    (n : ℕ) (hn : AlgebraicCurve.finrankAlong K φ = n)
    (σ : Fin n → (F' ≃ₐ[K] F')) (hσ : ∀ i, ((σ i : F' ≃ₐ[K] F') : F' →ₐ[K] F').comp φ = φ)
    (hinj : Function.Injective σ)
    (D : AlgebraicCurve.Divisor K F') :
    AlgebraicCurve.Divisor.pullbackAlong φ hφ (AlgebraicCurve.Divisor.pushforwardAlong φ hφ D) =
      ∑ i, AlgebraicCurve.SemilinearAut.ofAlgAut (σ i) • D := by
  classical
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : FiniteDimensional F F' := hfin
  let family (i : Fin n) : F' ≃ₐ[F] F' :=
    AlgEquiv.ofCommutes (R := F) (σ i).toRingEquiv (AlgHom.congr_fun (hσ i))
  have inj : Function.Injective family := by
    intro i j eq
    apply hinj
    exact AlgEquiv.ext fun x => congrArg (fun t : F' ≃ₐ[F] F' => t x) eq
  have degree : Module.finrank F F' = n := hn
  have : IsGalois F F' := by
    apply IsGalois.of_card_aut_eq_finrank
    refine le_antisymm ?_ ?_
    · rw [Nat.card_congr (algEquivEquivAlgHom F F').toEquiv]
      exact card_algHom_le_finrank F F' F'
    · rw [degree, ← Nat.card_fin n]
      exact Nat.card_le_card_of_injective family inj
  have count : Fintype.card (Fin n) = Fintype.card (F' ≃ₐ[F] F') := by
    rw [Fintype.card_fin, IsGalois.fintypeCard_aut_eq_finrank, degree]
  let e : Fin n ≃ (F' ≃ₐ[F] F') :=
    Equiv.ofBijective family ((Fintype.bijective_iff_injective_and_card family).mpr ⟨inj, count⟩)
  change pullback F' (pushforward F D) = _
  rw [← sum_galois_smul_eq_pullback_pushforward]
  symm
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end AlgebraicCurve.Divisor
end ProofImplementation
