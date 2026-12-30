/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import StacksFrontier.RingTheory.Ideal.Annihilator.FlatBaseChange

/-!
# Descent of ideals in a tensor square

The contraction of an ideal is the annihilator of the class of one
in the quotient. Stacks 07T8 identifies its extension with the
annihilator of the corresponding tensor. This computes the contraction
along the opposite tensor inclusion.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace Ideal_map_comap_eq_self_of_map_includeLeft_eq_map_includeRight

universe u

open TensorProduct

namespace Ideal
open _root_.Ideal

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- Compatibility of an ideal with the two projections of the tensor square. -/
def DescentCondition (I : Ideal B) : Prop :=
  Ideal.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) I =
    Ideal.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom I

theorem map_comap_eq_self_of_descentCondition_of_section (σ : B →ₐ[A] A) (I : Ideal B)
    (hI : DescentCondition (A := A) I) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I := by
  let r := (Algebra.ofId A B).comp σ
  let f := Algebra.TensorProduct.lift (AlgHom.id A B) r fun _ _ => Commute.all _ _
  have left : f.toRingHom.comp
      (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) = RingHom.id B := by
    apply RingHom.ext
    intro x
    change f (x ⊗ₜ[A] (1 : B)) = x
    unfold f
    rw [Algebra.TensorProduct.lift_tmul, AlgHom.id_apply, map_one, mul_one]
  have right : f.toRingHom.comp
      (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom =
      (algebraMap A B).comp σ.toRingHom := by
    apply RingHom.ext
    intro x
    change f ((1 : B) ⊗ₜ[A] x) = r x
    unfold f
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  unfold DescentCondition at hI
  have replay := congrArg (Ideal.map f.toRingHom) hI
  rw [Ideal.map_map, Ideal.map_map, left, right, Ideal.map_id, ← Ideal.map_map] at replay
  apply le_antisymm Ideal.map_comap_le
  exact replay.le.trans (Ideal.map_mono (Ideal.map_le_iff_le_comap.mp replay.ge))

theorem descentCondition_map (I₀ : Ideal A) : DescentCondition (A := A) (I₀.map
  (algebraMap A B)) := by
  unfold DescentCondition
  rw [Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f : A →+* B ⊗[A] B => I₀.map f)
    (RingHom.ext fun a => Algebra.TensorProduct.tmul_one_eq_one_tmul a)

theorem comap_includeLeft_map_includeRight [Module.Flat A B] (I : Ideal B) :
    (I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)).comap
        (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      (I.comap (algebraMap A B)).map (algebraMap A B) := by
  let q := Ideal.Quotient.mkₐ A I
  let g := Algebra.TensorProduct.map (AlgHom.id A B) q
  have ann : I.comap (algebraMap A B) = Ideal.torsionOf A (B ⧸ I) 1 := by
    ext a
    rw [Ideal.mem_comap, Ideal.mem_torsionOf_iff, Algebra.smul_def, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  have ker : RingHom.ker (g : B ⊗[A] B →+* B ⊗[A] (B ⧸ I)) =
      I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B) := by
    have eq : RingHom.ker (q : B →+* B ⧸ I) = I := Ideal.mk_ker
    unfold g
    rw [Algebra.TensorProduct.lTensor_ker q Ideal.Quotient.mk_surjective, eq]
    rfl
  rw [← ker, ann, ann_extension_eq_ann_baseChange_elem]
  ext b
  rw [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_torsionOf_iff]
  change g (b ⊗ₜ[A] (1 : B)) = 0 ↔ b • ((1 : B) ⊗ₜ[A] (1 : B ⧸ I)) = 0
  unfold g
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem map_comap_eq_self_of_descentCondition [Module.FaithfullyFlat A B] (I : Ideal B)
    (hI : DescentCondition (A := A) I) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I := by
  unfold DescentCondition at hI
  erw [← comap_includeLeft_map_includeRight, ← hI]
  exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := B ⊗[A] B) I

end Ideal

theorem _root_.Ideal.map_comap_eq_self_of_map_includeLeft_eq_map_includeRight
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (I : Ideal B)
    (hI : I.map (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] B) =
      I.map ((Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) : B →+* B ⊗[A] B)) :
    (I.comap (algebraMap A B)).map (algebraMap A B) = I :=
  Ideal.map_comap_eq_self_of_descentCondition I hI
end Ideal_map_comap_eq_self_of_map_includeLeft_eq_map_includeRight
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
