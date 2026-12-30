/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.FiniteEtale.Algebra.IdempotentFactor
public import Nyll.SchemeTheory.FiniteEtale.Algebra.JacobsonSection
public import Nyll.SchemeTheory.RingTheory.Henselian.HenselianIdempotents
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.RingTheory.Etale.Finite
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.TensorProduct.Finite
public import Nyll.SchemeTheory.FiniteEtale.Algebra.EtaleSection
public import Nyll.SchemeTheory.RingTheory.IntegralClosure.JacobsonIntegral
import StacksFrontier.RingTheory.Henselian.Pair.Lifting.Algebra
import StacksFrontier.RingTheory.Henselian.Pair.Operations

/-!
# Lifting maps of finite étale algebras over a Henselian pair

A finite algebra over a Henselian pair inherits a Henselian pair along the
extended ideal by Stacks Tag 09XK. Stacks Tag 0H74 lifts the resulting sections,
and lifts algebra maps to the integral algebra directly.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.FiniteEtale

/-- Every algebra map between the reductions of finite étale algebras over
a Henselian pair lifts to an algebra map over the original base. -/
theorem quotientBaseChange_surjective_of_henselian
    {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R B] [Algebra.Etale R B]
    (I : Ideal R) [HenselianRing R I] :
    Function.Surjective (fun f : A →ₐ[R] B ↦ f.quotientBaseChange I) := by
  intro φ
  let J : Ideal B := I.map (algebraMap R B)
  let φR : A →ₐ[R] B ⧸ J :=
    (φ.restrictScalars R).comp (Ideal.Quotient.mkₐ R (I.map (algebraMap R A)))
  obtain ⟨f, hf⟩ := exists_lift_of_smooth_of_henselianPair J
    (henselianPair_map_of_isIntegral (B := B) I (henselianPair_of_henselianRing R I)) φR
  refine ⟨f, AlgHom.ext fun x ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk J (f a) = φR a
  exact DFunLike.congr_fun hf a

/-- The canonical tensor-product base change is surjective on maps of
finite étale algebras over a Henselian pair. -/
theorem baseChange_surjective_of_henselian
    {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Finite R A] [Algebra.Etale R A]
    [Module.Finite R B] [Algebra.Etale R B]
    (I : Ideal R) [HenselianRing R I] :
    Function.Surjective (fun f : A →ₐ[R] B ↦
      Algebra.TensorProduct.map (.id (R ⧸ I) (R ⧸ I)) f) := by
  intro ψ
  let eA := Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I
  let eB := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I
  let φ := eB.symm.toAlgHom.comp (ψ.comp eA.toAlgHom)
  obtain ⟨f, hf⟩ := quotientBaseChange_surjective_of_henselian I φ
  refine ⟨f, AlgHom.ext fun t ↦ ?_⟩
  obtain ⟨x, rfl⟩ := eA.surjective t
  have h := AlgHom.congr_fun (f.quotientBaseChange_tensorProduct I) x
  change f.quotientBaseChange I = φ at hf
  rw [hf] at h
  change eB (φ x) =
    (Algebra.TensorProduct.map (.id (R ⧸ I) (R ⧸ I)) f) (eA x) at h
  change (Algebra.TensorProduct.map (.id (R ⧸ I) (R ⧸ I)) f) (eA x) =
    ψ (eA x)
  calc
    _ = eB (φ x) := h.symm
    _ = eB (eB.symm (ψ (eA x))) := by
      simp only [φ, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    _ = ψ (eA x) := eB.apply_symm_apply _

end Algebra.FiniteEtale

namespace CommAlgCat.FiniteEtale

open CategoryTheory

/-- Reduction of finite étale algebras over a Henselian pair is full. -/
theorem baseChange_full_of_henselian
    {R : Type u} [CommRing R] (I : Ideal R) [HenselianRing R I] :
    (baseChange R (R ⧸ I) : CommAlgCat.FiniteEtale.{v} R ⥤
      CommAlgCat.FiniteEtale.{max u v} (R ⧸ I)).Full where
  map_surjective {A B} φ := by
    obtain ⟨f, hf⟩ := Algebra.FiniteEtale.baseChange_surjective_of_henselian I φ.hom.hom
    refine ⟨FiniteEtale.ofHom f, ?_⟩
    apply ObjectProperty.hom_ext
    apply CommAlgCat.Hom.ext
    exact hf

end CommAlgCat.FiniteEtale
