/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The short exact sequences of an augmented resolution

An exact augmented chain complex is recorded with the augmentation
target at index zero. Splitting at the kernels of its differentials
gives the short exact sequences producing its Ext exact couple.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

open CategoryTheory.Limits

/-- An exact sequence extending infinitely to the left and ending with
an epimorphism onto `obj 0`. -/
structure ExactTower (A : Type*) [Category* A] [Abelian A] where
  /-- The augmentation target at zero and the resolution terms thereafter. -/
  obj : ℕ → A
  /-- The augmentation, followed by the differentials. -/
  d : ∀ i, obj (i + 1) ⟶ obj i
  /-- Adjacent differentials compose to zero. -/
  zero : ∀ i, d (i + 1) ≫ d i = 0
  /-- Exactness at the resolution terms. -/
  exact : ∀ i, (ShortComplex.mk _ _ (zero i)).Exact
  /-- The augmentation is an epimorphism. -/
  epi : Epi (d 0)

namespace ExactTower

noncomputable section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (P : ExactTower A)

/-- Apply an exact functor termwise. -/
def map (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    ExactTower B where
  obj i := F.obj (P.obj i)
  d i := F.map (P.d i)
  zero i := by rw [← F.map_comp, P.zero, F.map_zero]
  exact i := (P.exact i).map F
  epi := by have := P.epi; infer_instance

/-- Successive kernels, starting with the augmentation target. -/
def cycles : ℕ → A
  | 0 => P.obj 0
  | i + 1 => kernel (P.d i)

/-- Inclusion of a kernel into the corresponding resolution term. -/
def inclusion : ∀ i, P.cycles i ⟶ P.obj i
  | 0 => 𝟙 _
  | i + 1 => kernel.ι (P.d i)

instance (i : ℕ) : Mono (P.inclusion i) := by
  cases i with
  | zero => exact inferInstanceAs (Mono (𝟙 (P.obj 0)))
  | succ i => exact inferInstanceAs (Mono (kernel.ι (P.d i)))

/-- The differential with target restricted to the kernel. -/
def projection : ∀ i, P.obj (i + 1) ⟶ P.cycles i
  | 0 => P.d 0
  | i + 1 => kernel.lift (P.d i) _ (P.zero i)

@[reassoc]
theorem projection_inclusion (i : ℕ) : P.projection i ≫ P.inclusion i = P.d i := by
  cases i with
  | zero => exact Category.comp_id _
  | succ i => exact kernel.lift_ι _ _ _

instance (i : ℕ) : Epi (P.projection i) := by
  cases i with
  | zero => exact P.epi
  | succ i => exact (P.exact i).epi_kernelLift

/-- The short complex corresponding to a single term. -/
abbrev sequence (i : ℕ) : ShortComplex A :=
  ShortComplex.mk (P.inclusion (i + 1)) (P.projection i) (by
    rw [← cancel_mono (P.inclusion i), Category.assoc, projection_inclusion, zero_comp]
    exact kernel.condition _)

/-- The short exact sequences whose connecting maps define the exact couple. -/
theorem shortExact (i : ℕ) : (P.sequence i).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_
    (inferInstanceAs (Mono (P.inclusion (i + 1)))) (inferInstanceAs (Epi (P.projection i)))
  apply ShortComplex.exact_of_f_is_kernel
  have h {U : A} (f : U ⟶ P.obj (i + 1)) (hf : f ≫ P.projection i = 0) :
      f ≫ P.d i = 0 := by
    rw [← projection_inclusion, ← Category.assoc, hf, zero_comp]
  exact KernelFork.IsLimit.ofι _ _ (fun f hf ↦ kernel.lift _ f (h f hf))
    (fun f hf ↦ kernel.lift_ι _ f (h f hf))
    (fun f hf g hg ↦ (cancel_mono (kernel.ι (P.d i))).mp
      (hg.trans (kernel.lift_ι _ f (h f hf)).symm))

end

end ExactTower

end EtaleHomotopy
