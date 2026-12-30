/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.Multisection.Existence
public import Nyll.SchemeTheory.Etale.Multisection.Shrinking
public import Mathlib.RingTheory.AdjoinRoot
import StacksFrontier.RingTheory.Etale.Lifting

/-!
# Multisections through étale neighbourhoods of monic divisors

Lift a finite étale cover of a monic divisor to an étale scheme over the
line. Every affine étale neighbourhood of the cover in this lift admits
a finite étale multisection over the original base.
-/

@[expose] public section

open Polynomial

namespace Algebra.EtaleMultisection

universe u

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
variable {f : R[X]} {p : ℕ}

private lemma multisection_near_fibre
    {C D : Type u} [CommRing C] [CommRing D] [Algebra R C] [Algebra R D]
    [Algebra R[X] C] [Algebra R[X] D] [IsScalarTower R R[X] C] [IsScalarTower R R[X] D]
    [Etale R[X] C] [Module.Finite R D] [Module.FaithfullyFlat R D]
    (hf : f.Monic) (hd : 0 < f.natDegree) (hp : p.Prime) (hp0 : (p : R) = 0)
    (I : Ideal C) (hI : I = Ideal.span {algebraMap R[X] C f}) (e : (C ⧸ I) ≃ₐ[R[X]] D)
    (B : Type u) [CommRing B] [Algebra C B] [Algebra R B] [IsScalarTower R C B]
    [Etale C B] (σ : B →ₐ[C] C ⧸ I) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E), Module.Finite R E ∧
      Etale R E ∧ Module.FaithfullyFlat R E ∧ Nonempty (B →ₐ[R] E) := by
  have := FiniteType.isNoetherianRing R[X] C
  have := FiniteType.isNoetherianRing C B
  obtain ⟨u, ε, hε⟩ := exists_shrinking I σ
  let F := Localization.Away u
  let := ((algebraMap C F).comp (algebraMap R[X] C)).toAlgebra
  have : IsScalarTower R[X] C F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R[X] F := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R C F, IsScalarTower.algebraMap_apply R R[X] C,
      IsScalarTower.algebraMap_apply R[X] C F]
  have : Etale B F := Etale.of_isLocalizationAway u
  have := Etale.comp C B F
  have := Etale.comp R[X] C F
  let ψ := e.toAlgHom.comp (ε.restrictScalars R[X])
  have hψ : RingHom.ker ψ.toRingHom = Ideal.span {algebraMap R[X] F f} := by
    change RingHom.ker (e.toAlgHom.toRingHom.comp ε.toRingHom) = _
    rw [RingHom.ker_comp_of_injective _ e.injective]
    rw [hε, hI, Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply R[X] C F]
  obtain ⟨E, _, _, hE, hEt, hF, ⟨ι⟩⟩ := exists_finite_etale_multisection ψ
    PrimeSpectrum.comap_surjective_of_faithfullyFlat hf hd hψ hp hp0
  exact ⟨E, inferInstance, inferInstance, hE, hEt, hF, ⟨ι.comp (IsScalarTower.toAlgHom R B F)⟩⟩

/-- Lift the given finite étale cover of `Spec (AdjoinRoot f)` to a closed
subscheme of an affine scheme `Spec C` such that each affine étale neighbourhood
of the closed subscheme admits a finite étale multisection over `Spec R`. -/
theorem exists_neighbourhood_with_multisections (hf : f.Monic) (hd : 0 < f.natDegree)
    (hp : p.Prime) (hp0 : (p : R) = 0)
    (D : Type u) [CommRing D] [Algebra (AdjoinRoot f) D] [Algebra R D]
    [IsScalarTower R (AdjoinRoot f) D]
    [Module.Finite (AdjoinRoot f) D] [Etale (AdjoinRoot f) D]
    [Module.FaithfullyFlat (AdjoinRoot f) D] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (I : Ideal C),
      Nonempty ((C ⧸ I) ≃ₐ[R] D) ∧
      ∀ (B : Type u) [CommRing B] [Algebra C B] [Algebra R B] [IsScalarTower R C B]
        [Etale C B], (B →ₐ[C] C ⧸ I) →
        ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E), Module.Finite R E ∧
          Etale R E ∧ Module.FaithfullyFlat R E ∧ Nonempty (B →ₐ[R] E) := by
  let A := AdjoinRoot f
  have : Nontrivial A := (AdjoinRoot.nontrivial_iff_of_monic hf).mpr
    (natDegree_pos_iff_degree_pos.mp hd)
  have : Module.Free R A := Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
  have : Module.Finite R A := (AdjoinRoot.powerBasis' hf).finite
  have := Module.Finite.trans (R := R) (A := A) (M := D)
  have := Module.FaithfullyFlat.trans R A D
  let := (AdjoinRoot.mk f).toAlgebra
  let := ((algebraMap A D).comp (AdjoinRoot.mk f)).toAlgebra
  have : IsScalarTower R[X] A D := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R[X] D := IsScalarTower.of_algebraMap_eq fun r ↦
    IsScalarTower.algebraMap_apply R A D r
  obtain ⟨C, _, _, hC, ψ, hψ, hk⟩ := etale_lift_along_surjection R[X] A D
    AdjoinRoot.mk_surjective
  let := ((algebraMap R[X] C).comp (algebraMap R R[X])).toAlgebra
  have : IsScalarTower R R[X] C := IsScalarTower.of_algebraMap_eq' rfl
  let I := RingHom.ker ψ.toRingHom
  let e : (C ⧸ I) ≃ₐ[R[X]] D := Ideal.quotientKerAlgEquivOfSurjective hψ
  have hI : I = Ideal.span {algebraMap R[X] C f} := by
    have h : RingHom.ker (algebraMap R[X] A) = Ideal.span {f} := Ideal.mk_ker
    rw [h, Ideal.map_span, Set.image_singleton] at hk
    exact hk
  exact ⟨C, inferInstance, inferInstance, I, ⟨e.restrictScalars R⟩,
    multisection_near_fibre hf hd hp hp0 I hI e⟩

end Algebra.EtaleMultisection
