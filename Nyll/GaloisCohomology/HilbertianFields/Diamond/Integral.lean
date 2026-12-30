/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Theorem
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Affine
public import Nyll.GaloisCohomology.HilbertianFields.Rings.FractionField
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.Tactic.Ring

/-!
# The integral form of the diamond theorem

A single denominator clears every cubic in the diamond construction.
In particular the integral closure in a diamond field is Hilbertian.
See Fried–Jarden, Remark 15.2.4.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Diamond

variable {R K Ω : Type*} [CommRing R] [Field K] [Field Ω] [Algebra R K]
  [Algebra K Ω] [IsGalois K Ω]

/-- In any ring in the diamond field containing the image of the ground
parameter ring and having the prescribed fraction field, one can find
simultaneous integral specializations. -/
theorem IsHilbertianOver.diamond (h : IsHilbertianOver R K)
    (M A B : IntermediateField K Ω) [IsGalois K A] [IsGalois K B]
    (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B)
    (S : Type*) [CommRing S] [IsDomain S] [Algebra S M] [IsFractionRing S M]
    [Algebra R M] [IsScalarTower R K M] [Algebra R S] [IsScalarTower R S M] :
    IsHilbertianOver S M := by
  have : Infinite K := h.isHilbertian.infinite
  obtain ⟨m, hm⟩ := exists_tendsto_hilbertFilter_of_diamond M A B hsub hA hB
  obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj (nonZeroDivisors S) m
  have hd : algebraMap S M (d : S) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.property
  apply isHilbertianOver_of_bounded_denominators (pow_ne_zero 3 hd)
  intro ι _ t ht
  obtain ⟨a, ha⟩ := h.exists_mem_of_tendsto (hm ι) ht
  refine ⟨_, ha, fun i => ?_⟩
  let b (j : Fin 4) := algebraMap R S (a (i, j))
  have he (j : Fin 4) : algebraMap S M (b j) =
      algebraMap K M (algebraMap R K (a (i, j))) := by
    rw [← IsScalarTower.algebraMap_apply R K M]
    exact (IsScalarTower.algebraMap_apply R S M _).symm
  refine ⟨(d : S) ^ 3 * b 0 + d.val ^ 2 * n * b 1 + d.val * n ^ 2 * b 2 + n ^ 3 * b 3, ?_⟩
  change m * algebraMap S M (d : S) = algebraMap S M n at hnd
  simp only [cubicValue, Function.comp_apply, show algebraMap M M m = m from rfl,
    map_add, map_mul, map_pow, ← hnd, he]
  ring

/-- The integral closure of a Hilbertian domain in a diamond field
is itself a Hilbertian domain. -/
theorem IsHilbertianRing.diamond [IsDomain R] [IsFractionRing R K]
    (h : IsHilbertianRing R) (M A B : IntermediateField K Ω)
    [IsGalois K A] [IsGalois K B]
    (hsub : M ≤ A ⊔ B) (hA : ¬ M ≤ A) (hB : ¬ M ≤ B)
    [Algebra R M] [IsScalarTower R K M] :
    IsHilbertianRing (integralClosure R M) := by
  have : Algebra.IsAlgebraic R M :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K M)
  have : IsFractionRing (integralClosure R M) M :=
    integralClosure.isFractionRing_of_algebraic fun _ hx =>
      IsFractionRing.to_map_eq_zero_iff.mp ((map_eq_zero (algebraMap K M)).mp
        ((IsScalarTower.algebraMap_apply R K M _).symm.trans hx))
  exact (isHilbertianRing_iff (K := M)).mpr
    ((isHilbertianRing_iff (K := K)).mp h |>.diamond M A B hsub hA hB _)

end HilbertianFields
