/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.TameKummerEvaluation
import Nyll.JannsenWingberg.Profinite.ProfinitePower
import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger

/-! # Reduction on the original marked tame section -/

public section

noncomputable section

open ClassFormation

namespace JannsenWingberg.Arithmetic

/-- On an open tame subgroup with the normalized degree, two continuous homomorphisms
into the same discrete group of `p`-power exponent agree if they agree on the
marked Frobenius power. -/
theorem tamePowerCharacters_eq_of_frobenius (p f r : ℕ)
    (J : OpenSubgroup (TamePresentation.Carrier p)) (d : J →ₜ* ZHatMul)
    (hd : ∀ x : J, zHatMulNat f (d x).toAdd = (TamePresentation.degree p x.val).toAdd)
    (a : J) (ha : d a = Multiplicative.ofAdd (1 : ZHat))
    {A : Type*} [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (hA : ∀ x : A, x ^ p ^ r = 1) (χ ψ : J →ₜ* A) (h : χ a = ψ a) : χ = ψ := by
  let : IsTopologicalGroup J := inferInstanceAs (IsTopologicalGroup J.toSubgroup)
  let : CompactSpace ↥J.toSubgroup := J.isClosed.isClosedEmbedding_subtypeVal.compactSpace
  let b := profinitePowerHom a
  have hdb : d.comp b = ContinuousMonoidHom.id ZHatMul := by
    apply zHatMul_continuousHom_ext
    change d (profinitePower a 1) = Multiplicative.ofAdd (1 : ZHat)
    rw [profinitePower_one, ha]
  have hχψ : χ.comp b = ψ.comp b := by
    apply zHatMul_continuousHom_ext
    change χ (profinitePower a 1) = ψ (profinitePower a 1)
    rw [profinitePower_one, h]
  apply ContinuousMonoidHom.ext
  intro x
  let y := b (d x)
  have hy : d y = d x := DFunLike.congr_fun hdb (d x)
  have hdeg : TamePresentation.degree p y.val = TamePresentation.degree p x.val := by
    apply Multiplicative.toAdd.injective
    rw [← hd y, ← hd x, hy]
  have hinertia : ((x * y⁻¹ : J) : TamePresentation.Carrier p) ∈
      TamePresentation.inertiaSubgroup p := by
    rw [← TamePresentation.degree_kernel_eq_inertiaSubgroup]
    change TamePresentation.degree p (x.val * y.val⁻¹) = 1
    rw [map_mul, map_inv, hdeg, mul_inv_cancel]
  have hFactor (c : J →ₜ* A) : c x = c y := by
    have hc := tameCharacter_eq_one_of_mem_inertia p J c r hA (x * y⁻¹) hinertia
    rwa [map_mul, map_inv, mul_inv_eq_one] at hc
  exact (hFactor χ).trans ((DFunLike.congr_fun hχψ (d x)).trans (hFactor ψ).symm)

end JannsenWingberg.Arithmetic
