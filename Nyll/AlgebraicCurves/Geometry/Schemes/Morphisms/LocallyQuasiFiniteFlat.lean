/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.BaseChange
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# Locally Quasi Finite of flat of locally Quasi Finite generic Fiber
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Schemes.Proofs
namespace LocallyQuasiFinite_of_flat_of_locallyQuasiFinite_genericFiber

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem _root_.AlgebraicGeometry.LocallyQuasiFinite.of_flat_of_locallyQuasiFinite_genericFiber
    {R K : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.DimensionLEOne R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [Flat f] [LocallyOfFiniteType f]
    [LocallyQuasiFinite (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R K))))] :
    LocallyQuasiFinite f := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have hj : j (genericPoint (Spec (.of K))) = genericPoint (Spec (.of R)) := by
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R K) ⊥ = ⊥
    exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R K)
  have hgeneric (η : Y) (hη : η ∈ genericPoints Y) : quasiFiniteAt f η := by
    obtain ⟨x, hxη, hx⟩ := Flat.generalizingMap f
      ((genericPoint_spec (Spec (.of R))).specializes (Set.mem_univ (f η)))
    have hback : closure ({x} : Set Y) ⊆ closure ({η} : Set Y) :=
      hη.2 isIrreducible_singleton.closure (specializes_iff_closure_subset.mp hxη)
    have hEq : x = η := (hxη.antisymm (specializes_iff_closure_subset.mpr hback)).eq
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := j)
      η (genericPoint (Spec (.of K))) (by rw [hj, ← hx, hEq])
    have hq : z ∈ quasiFiniteLocus (pullback.snd f j) :=
      (mem_quasiFiniteLocus_iff _ _).mpr ((forall_quasiFiniteAt_iff _).mpr
        ⟨inferInstance, inferInstance⟩ z)
    rw [quasiFiniteLocus_eq_preimage_of_isPullback (IsPullback.of_hasPullback f j)] at hq
    change (pullback.fst f j) z ∈ quasiFiniteLocus f at hq
    rw [hz] at hq
    exact (mem_quasiFiniteLocus_iff _ _).mp hq
  have hdim : ringKrullDim R ≤ 1 := by
    have h : Ring.KrullDimLE 1 R := Ring.KrullDimLE.mk₁' fun _ hne hp =>
      Ring.DimensionLEOne.maximalOfPrime hne hp
    exact Ring.krullDimLE_iff.mp h
  refine ((forall_quasiFiniteAt_iff f).mp fun x => ?_).2
  let y : PrimeSpectrum R := f x
  have hlocal : ringKrullDim (Localization.AtPrime y.asIdeal) ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal (Localization.AtPrime y.asIdeal)]
    exact (Ideal.height_le_ringKrullDim_of_isPrime (I := y.asIdeal)).trans hdim
  have hstalk : ringKrullDim ((Spec (.of R)).presheaf.stalk (f x)) ≤ 1 :=
    (ringKrullDim_eq_of_ringEquiv (Spec.stalkIso
      (.of R) y).commRingCatIsoToRingEquiv).trans_le hlocal
  exact quasiFiniteAt_of_target_stalk_dimension_le_one f (f x) inferInstance hstalk
    (Or.inr (Or.inr (Or.inl hgeneric))) x rfl
end LocallyQuasiFinite_of_flat_of_locallyQuasiFinite_genericFiber
end AlgebraicCurves.Geometry.Schemes.Proofs
end ProofImplementation
