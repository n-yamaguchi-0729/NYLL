/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.IntegralClosure.JacobsonIntegral
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.TensorProduct.Quotient
import Nyll.SchemeTheory.RingTheory.QuotientBaseChange
import Mathlib.RingTheory.Smooth.Flat
import StacksFrontier.RingTheory.ZariskiPair

/-!
# Finite étale isomorphisms detected modulo a Jacobson ideal

Reduction modulo an ideal in the Jacobson radical reflects isomorphisms of
finite étale algebras. The quotient and tensor-product comparisons identify
the reduced map to which Stacks Tag 0ELZ applies.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.FiniteEtale

/-- A map of finite étale algebras that becomes bijective after reduction by a
Jacobson ideal was already bijective. -/
theorem bijective_of_baseChange_quotient
    {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R B] [Algebra.Etale R B]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) (f : A →ₐ[R] B)
    (hf : Function.Bijective
      (Algebra.TensorProduct.map (.id (R ⧸ I) (R ⧸ I)) f)) :
    Function.Bijective f := by
  let : Algebra A B := f.toAlgebra
  let : IsScalarTower R A B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Algebra.Etale A B := Algebra.Etale.of_restrictScalars R A B
  have : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  let JA : Ideal A := I.map (algebraMap R A)
  let JB : Ideal B := I.map (algebraMap R B)
  have hJB : JA.map (algebraMap A B) = JB := f.map_extendedIdeal I
  change Function.Bijective (algebraMap A B)
  have hJA : JA ≤ Ideal.jacobson ⊥ := Ideal.map_le_jacobson_bot_of_isIntegral hI
  refine bijective_algebraMap_of_bijective_quotientMap JA hJA ?_
  let eA := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I
  let eB := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  have hreduce : Function.Bijective (f.quotientBaseChange I) := by
    apply (Function.Bijective.of_comp_iff' eB.bijective _).mp
    change Function.Bijective (eB.toAlgHom.comp (f.quotientBaseChange I))
    rw [f.quotientBaseChange_tensorProduct I]
    exact hf.comp eA.bijective
  let q := Ideal.quotientMap (JA.map (algebraMap A B)) (algebraMap A B) Ideal.le_comap_map
  let e := Ideal.quotEquivOfEq hJB
  have hcomp : e.toRingHom.comp q = (f.quotientBaseChange I).toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.quotEquivOfEq_mk hJB (f a)
  apply (Function.Bijective.of_comp_iff' e.bijective q).mp
  change Function.Bijective (e.toRingHom.comp q)
  rw [hcomp]
  exact hreduce

end Algebra.FiniteEtale
