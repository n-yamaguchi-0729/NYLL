/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.LevelPolynomials
public import Nyll.EtaleCohomology.Frobenius.LimitElements
public import Nyll.EtaleCohomology.Classical.AdicFiniteness
public import Nyll.EtaleCohomology.Classical.AdicPullback
import Nyll.EtaleCohomology.Classical.AdicProjection

/-!
# Transferring a polynomial identity to the classical cohomology functor

The finite group comparisons respect the scheme endomorphism. No
naturality in the coefficient modulus is required of these comparisons.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial
open EtaleCohomology.Classical
open scoped nonZeroDivisors

namespace EtaleCohomology

universe u v

/-- An annihilating polynomial on a finite adic module presented as a
categorical limit also annihilates classical rational pullback if the
finite actions agree and the transition kernels are killed by ℓ. -/
theorem aeval_pullback_eq_zero_of_limit {X : Scheme.{u}} (g : X ⟶ X)
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (hf : Finite (finiteLevelCohomology X ℓ 0 i))
    (F : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]) [HasLimit F] [PreservesLimit F (forget _)]
    [Module.Finite ℤ_[ℓ] (limit F : ModuleCat.{v} ℤ_[ℓ])] (D : F ⟶ F)
    (ht : ∀ (n : ℕ) x, F.map (homOfLE (n.le_add_right 1)).op x = 0 → (ℓ : ℤ_[ℓ]) • x = 0)
    (e : ∀ n, finiteLevelCohomology X ℓ n i ≃ₗ[ℤ_[ℓ]] F.obj (op n))
    (he : ∀ n x, e n (finiteLevelCohomologyPullback ℓ g n i x) = D.app (op n) (e n x))
    (P : Polynomial ℚ_[ℓ])
    (h : aeval ((limMap D).hom.baseChange ℚ_[ℓ]) P = 0) :
    aeval (rationalEllAdicCohomologyPullback ℓ g i) P = 0 := by
  have : Module.Finite ℤ_[ℓ] (ellAdicCohomology X ℓ i) :=
    finite_ellAdicCohomology_of_mod X ℓ i hf
  have : ∀ n, Finite (F.obj (op n)) := fun n => by
    have := finite_finiteLevelCohomology_of_mod X ℓ i hf n
    exact Finite.of_equiv _ (e n).toEquiv
  let p : ℤ_[ℓ]⁰ := ⟨ℓ, mem_nonZeroDivisors_of_ne_zero
    (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero)⟩
  refine aeval_eq_zero_of_level_embeddings (B := fun n => F.obj (op n))
    ℚ_[ℓ] (ellAdicProjectionLinear X ℓ i) (fun n => (limit.π F (op n)).hom)
    (fun n => (F.map (homOfLE (n.le_add_right 1)).op).hom) p ?_ ?_
    (exists_limit_element_of_sequentialLimit F) ht (ellAdicCohomologyPullback ℓ g i)
    (limMap D).hom (fun n => (D.app (op n)).hom) ?_ ?_ (fun n => (e n).toLinearMap)
    (fun n => (e n).injective) (fun n x => he n (x.val n)) P h
  · intro r z
    change ellAdicProjection X ℓ i r z = 0 ↔ ∃ y, (ℓ : ℤ_[ℓ]) ^ (r + 1) • y = z
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    exact ellAdicProjection_eq_zero_iff X ℓ i hf r z
  · intro z hz
    exact ellAdicCohomology_ext X ℓ i fun r => (hz r).trans (map_zero _).symm
  · intro n x
    exact ConcreteCategory.congr_hom (D.naturality (homOfLE (n.le_add_right 1)).op).symm x
  · intro n x
    exact ConcreteCategory.congr_hom (limMap_π D (op n)) x

end EtaleCohomology
