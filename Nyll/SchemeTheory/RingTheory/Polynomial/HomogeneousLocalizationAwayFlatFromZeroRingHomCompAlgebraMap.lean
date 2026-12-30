/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
public import Mathlib.RingTheory.RingHom.Flat
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayFlatOverBase

/-!
# Flatness of the degree-zero localization

Apply the Stacks direct-limit criterion with threshold zero. For submodule
gradings the base map to the zero piece is already the graded projection.
-/

@[expose] public section

universe u v

open DirectSum

namespace HomogeneousLocalization.Away

/-- Flat graded pieces give a flat affine chart over the coefficient ring. -/
theorem flat_fromZeroRingHom_comp_algebraMap_of_forall_flat
    {S : Type u} [CommRing S] {A : Type v} [CommRing A] [Algebra S A]
    (𝒜 : ℕ → Submodule S A) [GradedAlgebra 𝒜]
    (hflat : ∀ n : ℕ, Module.Flat S (𝒜 n))
    {d : ℕ} (f : A) (hf : f ∈ 𝒜 d) :
    ((HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers f)).comp
        ((GradedRing.projZeroRingHom' 𝒜).comp (algebraMap S A))).Flat := by
  have base (r : S) : algebraMap S A r ∈ 𝒜 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (𝒜 0).smul_mem r (SetLike.one_mem_graded 𝒜)
  have comparison : GradedRing.toGradeZero 𝒜 base =
      (GradedRing.projZeroRingHom' 𝒜).comp (algebraMap S A) := by
    refine RingHom.ext fun r => Subtype.ext ?_
    rw [GradedRing.coe_toGradeZero_apply, RingHom.comp_apply,
      GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
      decompose_of_mem_same 𝒜 (base r)]
  rw [← comparison]
  apply flat_fromZeroRingHom_comp 𝒜 base f hf 0
  intro n _
  have same (i : ℕ) : GradedRing.toSubmodules 𝒜 base i = 𝒜 i :=
    Submodule.ext fun _ => Iff.rfl
  rw [same]
  exact hflat _

end HomogeneousLocalization.Away
