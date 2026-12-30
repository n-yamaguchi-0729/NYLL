/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import StacksFrontier.LinearAlgebra.TensorProduct.SubmoduleBaseChange

/-!
# Descent of kernel dimensions and exactness conditions along field extensions
-/

@[expose] public section

open scoped TensorProduct

universe u

section

variable {R : Type u} [CommRing R] {K K' : Type u} [Field K] [Field K']
    [Algebra R K] [Algebra R K'] [Algebra K K'] [IsScalarTower R K K']
    {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]

private theorem map_ker_baseChange_tower (f : X →ₗ[R] Y) :
    (LinearMap.ker ((f.baseChange K).baseChange K')).map
        (TensorProduct.AlgebraTensorModule.cancelBaseChange R K K' K' X).toLinearMap =
      LinearMap.ker (f.baseChange K') := by
  rw [LinearMap.baseChange_baseChange, LinearEquiv.ker_comp, LinearMap.ker_comp,
    Submodule.map_comap_eq_of_surjective
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R K K' K' X).surjective]

private theorem ker_le_range_descend (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z)
    (h : LinearMap.ker (g.baseChange K') ≤ LinearMap.range (f.baseChange K')) :
    LinearMap.ker (g.baseChange K) ≤ LinearMap.range (f.baseChange K) := by
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R K K' K' Y
  have range_eq : (LinearMap.range ((f.baseChange K).baseChange K')).map e.toLinearMap =
      LinearMap.range (f.baseChange K') := by
    rw [LinearMap.baseChange_baseChange, LinearMap.range_comp, LinearMap.range_comp,
      LinearEquiv.range, Submodule.map_top, ← Submodule.map_comp, LinearEquiv.comp_symm,
      Submodule.map_id]
  have transferred : LinearMap.ker ((g.baseChange K).baseChange K') ≤
      LinearMap.range ((f.baseChange K).baseChange K') := by
    apply (Submodule.map_le_map_iff_of_injective e.injective _ _).mp
    rw [map_ker_baseChange_tower, range_eq]
    exact h
  have cycles : (LinearMap.ker (g.baseChange K)).baseChange K' =
      LinearMap.ker ((g.baseChange K).baseChange K') :=
    (Module.Flat.ker_lTensor_eq K' K' (g.baseChange K)).symm
  apply (Submodule.baseChange_le_iff (A := K')).mp
  rwa [cycles, ← LinearMap.range_baseChange]

private theorem finrank_ker_descend (f : X →ₗ[R] Y) :
    Module.finrank K' (LinearMap.ker (f.baseChange K')) =
      Module.finrank K (LinearMap.ker (f.baseChange K)) := by
  let e := (TensorProduct.AlgebraTensorModule.cancelBaseChange R K K' K' X).ofSubmodules
    _ _ (map_ker_baseChange_tower f)
  rw [← e.finrank_eq]
  change Module.finrank K' (LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor K' K'
    (f.baseChange K))) = _
  rw [← (LinearMap.tensorKerEquiv K' K' (f.baseChange K)).finrank_eq]
  let _ : Module.Free K ↥(LinearMap.ker (f.baseChange K)) :=
    Module.Free.of_divisionRing K ↥(LinearMap.ker (f.baseChange K))
  exact Module.finrank_baseChange (R := K') (S := K) (M' := ↥(LinearMap.ker (f.baseChange K)))

end

/-- Extending a field preserves the kernel dimension and reflects containment in the preceding
image in a sequence of linear maps. -/
theorem Module.ker_baseChange_le_range_and_finrank_eq_of_field_extension
    {R : Type u} [CommRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1))
    {F : Type u} [AddCommGroup F] [Module R F] (Θ : F →ₗ[R] C 0)
    (K : Type u) [Field K] [Algebra R K] (K' : Type u) [Field K'] [Algebra R K'] [Algebra K K']
    [IsScalarTower R K K'] (r : ℕ)
    (h1 : ∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange K') ≤ LinearMap.range ((d i).baseChange
      K'))
    (h2 : LinearMap.ker ((d 0).baseChange K') ≤ LinearMap.range (Θ.baseChange K'))
    (h3 : Module.finrank K' (LinearMap.ker ((d 0).baseChange K')) = r) :
    (∀ i : ℕ, LinearMap.ker ((d (i + 1)).baseChange K) ≤ LinearMap.range ((d i).baseChange K)) ∧
    LinearMap.ker ((d 0).baseChange K) ≤ LinearMap.range (Θ.baseChange K) ∧
    Module.finrank K (LinearMap.ker ((d 0).baseChange K)) = r := by
  refine ⟨fun i => ker_le_range_descend (d i) (d (i + 1)) (h1 i),
    ker_le_range_descend Θ (d 0) h2, ?_⟩
  rw [← finrank_ker_descend (K := K) (K' := K') (d 0), h3]
