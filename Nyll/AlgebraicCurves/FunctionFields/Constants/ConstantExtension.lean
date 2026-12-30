/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveTranscendentalPerfectField
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.FinrankAdjoinEqCardMulMemSpan
import Mathlib.RingTheory.Flat.Basic
import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowTranscendental
import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres

/-!
# Extending the constant field

Over algebraically closed constants the scalar extension is already a domain (Stacks 00I7).
For an arbitrary base the generic point of the coordinate line lifts to a prime (Stacks 00FK).
Both constructions use the same fraction-field and finite-module argument.
-/

public section

namespace AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldExtension

open AlgebraicCurve Polynomial IntermediateField
open scoped TensorProduct

universe u v w

namespace W4B

theorem transcendental_one_tmul {K₀ : Type*} [Field K₀] (K' : Type*) [Field K'] [Algebra K₀ K']
    {F₀ : Type*} [Field F₀] [Algebra K₀ F₀] {x : F₀} (hx : Transcendental K₀ x) :
    Transcendental K' ((1 : K') ⊗ₜ[K₀] x) := by
  apply transcendental_of_linearIndependent_pow
  simpa only [Algebra.TensorProduct.tmul_pow, one_pow] using
    Module.Flat.linearIndependent_one_tmul (S := K') (linearIndependent_pow_of_transcendental hx)

/-- The enlarged parameter field tensored with the original curve surjects onto the
new curve. Its range is finite over a field and hence closed under division. -/
private theorem finite_after_extension {K F k E : Type*} [Field K] [Field F] [Field k] [Field E]
    [Algebra K F] [Algebra K k] [Algebra k E] [Algebra K E] [Algebra F E]
    [IsScalarTower K k E] [IsScalarTower K F E] (x : F)
    (h : FiniteDimensional K⟮x⟯ F)
    (full : IntermediateField.adjoin k (Set.range (algebraMap F E)) = ⊤) :
    FiniteDimensional k⟮algebraMap F E x⟯ E := by
  let A := K⟮x⟯
  let B := k⟮algebraMap F E x⟯
  let j := IsScalarTower.toAlgHom K F E
  have land : A ≤ (B.restrictScalars K).comap j :=
    adjoin_simple_le_iff.mpr (mem_adjoin_simple_self k _)
  let : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  have towerF := IsScalarTower.of_algebraMap_eq (R := A) (S := F) (A := E) fun _ => rfl
  let : Algebra A B :=
    ((algebraMap A E).codRestrict B.toSubring (fun a => land a.property)).toAlgebra
  have towerB := IsScalarTower.of_algebraMap_eq (R := A) (S := B) (A := E) fun _ => rfl
  let m : B ⊗[A] F →ₐ[B] E := Algebra.TensorProduct.lift (Algebra.ofId B E)
    (IsScalarTower.toAlgHom A F E) (fun _ _ => Commute.all _ _)
  have : Module.Finite A F := h
  have unit (z : F) : m ((1 : B) ⊗ₜ[A] z) = algebraMap F E z := by
    change algebraMap B E 1 * algebraMap F E z = _
    rw [map_one, one_mul]
  exact Module.Finite.of_surjective m.toLinearMap
    (tensor_surjective_of_adjoin_range_eq_top m unit full)

private theorem fraction_model {K₀ : Type u} {F₀ : Type v} {K' : Type w}
    [Field K₀] [Field F₀] [Field K'] [Algebra K₀ F₀] [Algebra K₀ K']
    {x : F₀} (hfin : FiniteDimensional K₀⟮x⟯ F₀)
    {R : Type (max v w)} [CommRing R] [IsDomain R] [Algebra K' R]
    (q : K' ⊗[K₀] F₀ →ₐ[K'] R) (hq : Function.Surjective q)
    (tr : Transcendental K' (q ((1 : K') ⊗ₜ[K₀] x))) :
    ∃ (F' : Type (max v w)) (_ : Field F') (_ : Algebra K' F') (_ : Algebra F₀ F')
      (_ : Algebra K₀ F') (_ : IsScalarTower K₀ K' F') (_ : IsScalarTower K₀ F₀ F'),
      Transcendental K' (algebraMap F₀ F' x) ∧
      FiniteDimensional (IntermediateField.adjoin K' ({algebraMap F₀ F' x} : Set F')) F' ∧
      IntermediateField.adjoin K' (Set.range (algebraMap F₀ F')) = ⊤ := by
  let E := FractionRing R
  let : Algebra K₀ E := ((algebraMap K' E).comp (algebraMap K₀ K')).toAlgebra
  have : IsScalarTower K₀ K' E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := (IsScalarTower.toAlgHom K' R E).comp q
  let j : F₀ →ₐ[K₀] E := (f.restrictScalars K₀).comp Algebra.TensorProduct.includeRight
  let : Algebra F₀ E := j.toRingHom.toAlgebra
  have : IsScalarTower K₀ F₀ E := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let M := IntermediateField.adjoin K' (Set.range (algebraMap F₀ E))
  have contains : (⊤ : Subalgebra K' (K' ⊗[K₀] F₀)) ≤ M.toSubalgebra.comap f := by
    rw [← Algebra.TensorProduct.adjoin_one_tmul_image_eq_top (A := K') (Set.univ : Set F₀)
      (Algebra.adjoin_univ K₀ F₀)]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨z, -, rfl⟩
    exact subset_adjoin K' _ ⟨z, rfl⟩
  have inside (r : R) : algebraMap R E r ∈ M := by
    obtain ⟨a, rfl⟩ := hq r
    exact contains (show a ∈ (⊤ : Subalgebra K' (K' ⊗[K₀] F₀)) from trivial)
  have full : M = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    exact M.div_mem (inside a) (inside b)
  have tr' : Transcendental K' (algebraMap F₀ E x) :=
    (transcendental_algebraMap_iff (R := K') (S := R) (A := E)
      (IsFractionRing.injective R E)).mpr tr
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    tr', finite_after_extension (k := K') x hfin full, full⟩

theorem exists_constantFieldExtension_core (K₀ : Type u) (F₀ : Type v) (K' : Type w)
    [Field K₀] [Field F₀] [Field K'] [Algebra K₀ F₀] [Algebra K₀ K']
    {x : F₀} (hx : Transcendental K₀ x)
    (hfin : FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀) :
    ∃ (F' : Type (max v w)) (_ : Field F') (_ : Algebra K' F') (_ : Algebra F₀ F')
      (_ : Algebra K₀ F') (_ : IsScalarTower K₀ K' F') (_ : IsScalarTower K₀ F₀ F'),
      Transcendental K' (algebraMap F₀ F' x) ∧
      FiniteDimensional (IntermediateField.adjoin K' ({algebraMap F₀ F' x} : Set F')) F' ∧
      IntermediateField.adjoin K' (Set.range (algebraMap F₀ F')) = ⊤ := by
  let y := (1 : K') ⊗ₜ[K₀] x
  let i := (aeval y : K'[X] →ₐ[K'] K' ⊗[K₀] F₀).toRingHom
  have hi : Function.Injective i := transcendental_iff_injective.mp (transcendental_one_tmul K' hx)
  have minimal : (⊥ : Ideal K'[X]) ∈ minimalPrimes K'[X] := by
    change (⊥ : Ideal K'[X]) ∈ (⊥ : Ideal K'[X]).minimalPrimes
    rw [Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  obtain ⟨P, hp, he⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes_of_injective hi ⊥ minimal
  let q := Ideal.Quotient.mkₐ K' P
  refine fraction_model hfin q (fun z => Ideal.Quotient.mk_surjective z) ?_
  apply transcendental_iff.mpr
  intro p hz
  have hm : p ∈ P.comap i := by
    change i p ∈ P
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (aeval y p) = 0
    rw [← Polynomial.aeval_algHom_apply]
    exact hz
  rw [he] at hm
  exact hm

end W4B

theorem _root_.AlgebraicCurve.exists_constantFieldExtension (K₀ : Type u) (F₀ : Type v) (K' : Type
  w)
    [Field K₀] [Field F₀] [Field K'] [Algebra K₀ F₀] [Algebra K₀ K']
    [IsAlgClosed K₀] [CharZero K₀] [IsAlgClosed K']
    (hfg₀ : ∃ x : F₀, Transcendental K₀ x ∧
      FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀)
    [IsCurveOver K₀ F₀] [HasCanonicalDivisor (K := K₀) (F := F₀)] :
    ∃ (F' : Type (max v w)) (_ : Field F') (_ : Algebra K' F') (_ : Algebra F₀ F')
      (_ : Algebra K₀ F') (_ : IsScalarTower K₀ K' F') (_ : IsScalarTower K₀ F₀ F')
      (_ : IsCurveOver K' F') (_ : HasCanonicalDivisor (K := K') (F := F')),
      (∃ x : F', Transcendental K' x ∧
        FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F') ∧
      IntermediateField.adjoin K' (Set.range (algebraMap F₀ F')) = ⊤ := by
  obtain ⟨t, ht, hf⟩ := hfg₀
  let T := K' ⊗[K₀] F₀
  have : IsDomain T := isDomain_tensorProduct_of_isAlgClosed K₀ K' F₀
  obtain ⟨E, _, _, _, _, _, _, htr, hd, hgen⟩ :=
    W4B.fraction_model hf (AlgHom.id K' T) (fun z => ⟨z, rfl⟩)
      (W4B.transcendental_one_tmul K' ht)
  have : PerfectField K' := IsAlgClosed.perfectField K'
  have curve : IsCurveOver K' E := isCurveOver_of_transcendental_of_perfectField htr hd
  have : Algebra.EssFiniteType K' E := essFiniteType_of_finiteDimensional_adjoin_simple hd
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance,
    curve, hasCanonicalDivisor_of_isCurveOver, ⟨algebraMap F₀ E t, htr, hd⟩, hgen⟩

end AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldExtension
