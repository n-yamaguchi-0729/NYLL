/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.SchemeTheory.Cohomology.Sheaves.DoubleComplex
public import Nyll.AlgebraicCurves.Cohomology.Cech.BiCech

/-!
# Tensor products of finite Čech complexes

We check the bicomplex identities on pure tensors. Both axes have the same
orientation, so the interchange law needs no sign at this stage.
-/

@[expose] public section

noncomputable section

universe u

open TensorProduct AlgebraicGeometry

/-- Pull the indices and opens back without imposing affineness on the fibres. -/
@[reducible] def AlgebraicGeometry.Scheme.OrderedAffineCover.preimageFamily
    {P Y : Scheme.{u}} (K : Y.OrderedAffineCover) (q : P ⟶ Y) : P.OrderedOpenFamily where
  ι := K.ι
  U := fun i => q ⁻¹ᵁ (K.U i)

namespace CochainCx

/-- A nonnegative complex with a chosen vanishing threshold, inclusive. -/
structure Bounded (R : Type u) [CommRing R] where
  /-- Underlying types in each degree. -/
  X : ℕ → Type u
  /-- Additive group in each degree. -/
  [abGrp : (i : ℕ) → AddCommGroup (X i)]
  /-- Scalar action in each degree. -/
  [modR : (i : ℕ) → Module R (X i)]
  /-- Differential raising degree by one. -/
  d : (i : ℕ) → X i →ₗ[R] X (i + 1)
  /-- Consecutive differentials compose to zero. -/
  d_sq : ∀ i, (d (i + 1)).comp (d i) = 0
  /-- Upper bound on the nonzero terms. -/
  N : ℕ
  /-- Terms vanish from the bound onwards. -/
  hBound : ∀ i, N ≤ i → Subsingleton (X i)

attribute [instance] Bounded.abGrp Bounded.modR

namespace Bounded

variable {R : Type u} [CommRing R] (C D : Bounded R)

/-- Boundaries as a submodule of cycles, with no incoming map at degree zero. -/
def B (n : ℕ) : Submodule R (LinearMap.ker (C.d n)) :=
  Nat.casesOn (motive := fun i => Submodule R (LinearMap.ker (C.d i))) n ⊥
    fun i => Submodule.comap (LinearMap.ker (C.d (i + 1))).subtype (C.d i).range

/-- Cycles modulo boundaries. -/
abbrev H (n : ℕ) : Type u := (C.d n).ker ⧸ C.B n

/-- Degreewise cohomology rank. -/
abbrev hfinrank (n : ℕ) : ℕ := Module.finrank R (C.H n)

private theorem consecutive (i : ℕ) (x : C.X i) : C.d (i + 1) (C.d i x) = 0 :=
  DFunLike.congr_fun (C.d_sq i) x

/-- External tensor product before totalization. -/
def tensor : DoubleComplex.Bounded R where
  N := max C.N D.N
  C i j := C.X i ⊗[R] D.X j
  dH i j := (C.d i).rTensor (D.X j)
  dV i j := (D.d j).lTensor (C.X i)
  dHV_comm _ _ := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  dH_sq i _ := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
      C.consecutive i x, TensorProduct.zero_tmul, LinearMap.zero_apply]
  dV_sq _ j := by
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      D.consecutive j y, TensorProduct.tmul_zero, LinearMap.zero_apply]
  hBound i j h := h.elim
    (fun hi => by
      let := C.hBound i (max_le_iff.mp hi).1
      infer_instance)
    (fun hj => by
      let := D.hBound j (max_le_iff.mp hj).2
      infer_instance)

/-- An ordered affine cover with m indices has no tuples in degrees ≥ m. -/
def ofCech {V : Scheme.{u}} {π : V ⟶ Spec (CommRingCat.of R)}
    (F : OModulePresheaf π) (K : V.OrderedAffineCover) : Bounded R where
  X := F.cochain K
  d := F.d K
  d_sq := F.d_comp_d K
  N := Fintype.card K.ι
  hBound := fun _ => F.subsingleton_cochain_of_card_le K

end Bounded

end CochainCx

end
