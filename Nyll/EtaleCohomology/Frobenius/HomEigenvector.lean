/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# A Hom eigenvector as a nonzero intertwiner after scalar extension

For a finite-dimensional source, the natural map from scalar-extended
linear maps to linear maps of the scalar extensions is injective. An
eigenvector for conjugation therefore gives a nonzero map intertwining
the target action with a scalar multiple of the source action.
-/

public section

open scoped TensorProduct

namespace EtaleCohomology

variable {k L A B : Type*} [Field k] [Field L] [Algebra k L]
    [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

private theorem tensorProduct_tmul (c : L) (f : A →ₗ[k] B) :
    LinearMap.tensorProduct k L A B (c ⊗ₜ[k] f) = c • f.baseChange L := rfl

/-- Evaluation on a finite basis recovers the original tensor. -/
theorem injective_tensorProduct_of_finite [FiniteDimensional k A] :
    Function.Injective (LinearMap.tensorProduct k L A B) := by
  let b := Module.finBasis k A
  let s (i) : B →ₗ[k] A →ₗ[k] B :=
    { toFun := fun y => (b.coord i).smulRight y
      map_add' := fun _ _ => LinearMap.ext fun _ => smul_add _ _ _
      map_smul' := fun c y => LinearMap.ext fun a => smul_comm _ c y }
  have hsum (f : A →ₗ[k] B) : ∑ i, s i (f (b i)) = f := by
    refine LinearMap.ext fun a => ?_
    rw [LinearMap.sum_apply]
    change ∑ i, b.repr a i • f (b i) = f a
    simp only [← map_smul, ← map_sum, b.sum_repr]
  let t := LinearMap.tensorProduct k L A B
  let u (F : (L ⊗[k] A) →ₗ[L] L ⊗[k] B) :=
    ∑ i, (s i).baseChange L (F ((1 : L) ⊗ₜ[k] b i))
  suffices Function.LeftInverse u t from this.injective
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [u, map_add, LinearMap.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy]
  | tmul c f =>
    simp only [u, t, tensorProduct_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.tmul_sum, hsum]

variable (F : Module.End k A) (G : Module.End k B) (T : Module.End k (A →ₗ[k] B))
    (h : ∀ f, (T f).comp F = G.comp f)

include h in
private theorem conjugation_tensorProduct (x : L ⊗[k] (A →ₗ[k] B)) :
    (LinearMap.tensorProduct k L A B (T.baseChange L x)).comp (F.baseChange L) =
      (G.baseChange L).comp (LinearMap.tensorProduct k L A B x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  | tmul c f =>
    rw [LinearMap.baseChange_tmul, tensorProduct_tmul, tensorProduct_tmul,
      LinearMap.smul_comp, LinearMap.comp_smul, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp, h]

include h in
/-- An eigenvalue of the Hom action makes the two endomorphisms
intertwine after rescaling the source. -/
theorem exists_intertwiner_of_hom_eigenvalue [FiniteDimensional k A] {z : L}
    (hz : Module.End.HasEigenvalue (T.baseChange L) z) :
    ∃ u : (L ⊗[k] A) →ₗ[L] L ⊗[k] B, u ≠ 0 ∧
      ∀ a, u ((z • F.baseChange L) a) = G.baseChange L (u a) := by
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  refine ⟨LinearMap.tensorProduct k L A B x, ?_, ?_⟩
  · exact fun e => hx.2 (injective_tensorProduct_of_finite (e.trans (map_zero _).symm))
  · have he := conjugation_tensorProduct F G T h x
    rw [hx.apply_eq_smul, map_smul, LinearMap.smul_comp, ← LinearMap.comp_smul] at he
    exact LinearMap.congr_fun he

end EtaleCohomology
