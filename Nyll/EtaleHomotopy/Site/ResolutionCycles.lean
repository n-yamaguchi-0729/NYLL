/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The short exact sequences in an injective resolution

Splitting the resolution at its cycles gives successive dimension shifts.
The construction is natural for maps of resolutions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace EtaleHomotopy

open HomologicalComplex

noncomputable section

namespace Resolution

variable {A : Type*} [Category* A] [Abelian A] {F G : A}
  (I : InjectiveResolution F) (J : InjectiveResolution G)

/-- Identify the resolved object with the cycles in degree zero. -/
def augmentation : F ≅ I.cocomplex.cycles 0 :=
  I.isLimitKernelFork.conePointUniqueUpToIso
    (I.cocomplex.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0))

@[reassoc]
theorem augmentation_iCycles :
    (augmentation I).hom ≫ I.cocomplex.iCycles 0 = I.ι.f 0 :=
  I.isLimitKernelFork.conePointUniqueUpToIso_hom_comp
    (I.cocomplex.cyclesIsKernel 0 1 (CochainComplex.next ℕ 0)) WalkingParallelPair.zero

theorem augmentation_naturality (f : F ⟶ G) (g : I.cocomplex ⟶ J.cocomplex)
    (h : I.ι.f 0 ≫ g.f 0 = f ≫ J.ι.f 0) :
    (augmentation I).hom ≫ cyclesMap g 0 = f ≫ (augmentation J).hom := by
  rw [← cancel_mono (J.cocomplex.iCycles 0), Category.assoc, cyclesMap_i,
    augmentation_iCycles_assoc, Category.assoc, augmentation_iCycles]
  exact h

/-- A term of the resolution between its two adjacent objects of cycles. -/
abbrev sequence (i : ℕ) : ShortComplex A :=
  ShortComplex.mk (I.cocomplex.iCycles i) (I.cocomplex.toCycles i (i + 1)) (by
    rw [← cancel_mono (I.cocomplex.iCycles (i + 1)), Category.assoc,
      toCycles_i, iCycles_d, zero_comp])

/-- All the sequences of cycles are short exact. -/
theorem shortExact (i : ℕ) : (sequence I i).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (inferInstanceAs (Mono (I.cocomplex.iCycles i)))
    (Preadditive.epi_of_isZero_cokernel' _ (I.cocomplex.homologyIsCokernel i (i + 1)
      (CochainComplex.prev_nat_succ i)) ((I.cocomplex.exactAt_iff_isZero_homology _).mp
        (I.cocomplex_exactAt_succ i)))
  apply ShortComplex.exact_of_f_is_kernel
  have h {T : A} (k : T ⟶ I.cocomplex.X i)
      (hk : k ≫ I.cocomplex.toCycles i (i + 1) = 0) : k ≫ I.cocomplex.d i (i + 1) = 0 := by
    rw [← I.cocomplex.toCycles_i i (i + 1), ← Category.assoc, hk, zero_comp]
  exact KernelFork.IsLimit.ofι _ _ (fun k hk ↦
    I.cocomplex.liftCycles k (i + 1) (CochainComplex.next ℕ i) (h k hk))
      (fun _ _ ↦ I.cocomplex.liftCycles_i _ _ _ _) (fun k hk m hm ↦ by
        rw [← cancel_mono (I.cocomplex.iCycles i), liftCycles_i]
        exact hm)

/-- A cochain map induces maps between successive exact sequences. -/
def sequenceMap (g : I.cocomplex ⟶ J.cocomplex) (i : ℕ) : sequence I i ⟶ sequence J i where
  τ₁ := cyclesMap g i
  τ₂ := g.f i
  τ₃ := cyclesMap g (i + 1)
  comm₁₂ := cyclesMap_i g i
  comm₂₃ := by
    change g.f i ≫ J.cocomplex.toCycles i (i + 1) =
      I.cocomplex.toCycles i (i + 1) ≫ cyclesMap g (i + 1)
    rw [← cancel_mono (J.cocomplex.iCycles (i + 1)), Category.assoc, toCycles_i,
      Category.assoc, cyclesMap_i, toCycles_i_assoc, g.comm]

end Resolution

end

end EtaleHomotopy
