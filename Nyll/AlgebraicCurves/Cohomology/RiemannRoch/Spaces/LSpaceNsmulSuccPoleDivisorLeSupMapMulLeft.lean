module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.MulMemLSpaceNsmulSuccReflects

/-!
# LSpace nsmul succ pole Divisor le sup map mul Left of ell eq
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.LSpaceNsmulSuccPoleDivisorLeSup

open AlgebraicCurve

theorem _root_.AlgebraicCurve.lSpace_nsmul_succ_poleDivisor_le_sup_map_mulLeft_of_ell_eq
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)))
    (M₀ d g₀ : ℕ)
    (hell : ∀ N, M₀ ≤ N → (ell (N • D) : ℤ) = N * d + 1 - g₀)
    (m : ℕ) (hm : M₀ + 1 ≤ m) :
    (LSpace ((m + 1) • D) : Submodule K F)
      ≤ LSpace (m • D) ⊔ (LSpace (m • D)).map (LinearMap.mulLeft K x) := by
  by_cases hx : x = 0
  · have hzero : D = 0 := by
      ext v
      simpa only [hx, Place.ord_zero, neg_zero, max_self, zero_apply] using hD v
    simp only [hzero, smul_zero]
    exact le_sup_left
  let φ := Units.mulLeftLinearEquiv K F (Units.mk0 x hx)
  let V (t : ℕ) : Submodule K F := LSpace (t • D)
  let p := m - 1
  have hp : p + 1 = m := by
    dsimp only [p]
    omega
  have hD0 : 0 ≤ D := fun v => (hD v).symm ▸ le_max_left 0 _
  have hmono : Monotone V := fun a b hab =>
    lSpace_mono fun v => by
      simpa only [smul_apply] using nsmul_le_nsmul_left (hD0 v) hab
  have hshift (n : ℕ) : V n ≤ (V (n + 1)).comap φ.toLinearMap :=
    fun y hy => (mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD n).1 y hy
  have hcomap : (V m).comap φ.toLinearMap ⊓ V m = V p := by
    apply le_antisymm
    · intro y hy
      have h := (mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD p).2
      rw [hp] at h
      exact h y hy.2 hy.1
    · refine le_inf ?_ (hmono (Nat.sub_le _ _))
      simpa only [hp] using hshift p
  have hinf : V m ⊓ (V m).map φ.toLinearMap = (V p).map φ.toLinearMap := by
    have h := congrArg (Submodule.map φ.toLinearMap) hcomap
    rwa [Submodule.map_inf _ φ.injective, Submodule.map_comap_eq_of_surjective φ.surjective] at h
  have hsub : V m ⊔ (V m).map φ.toLinearMap ≤ V (m + 1) :=
    sup_le (hmono m.le_succ) (Submodule.map_le_iff_le_comap.mpr (hshift m))
  have : FiniteDimensional K (V m) := hFD m
  have : FiniteDimensional K (V (m + 1)) := hFD (m + 1)
  have : FiniteDimensional K ((V m).map φ.toLinearMap) :=
    LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective _ φ.injective (V m))
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (V m) ((V m).map φ.toLinearMap)
  rw [hinf, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq] at hdim
  have hdimZ := congrArg (fun t : ℕ => (t : ℤ)) hdim
  push_cast at hdimZ
  change (_ : ℤ) + (ell (p • D) : ℤ) = (ell (m • D) : ℤ) + (ell (m • D) : ℤ) at hdimZ
  have hp0 : M₀ ≤ p := by
    dsimp only [p]
    omega
  rw [hell p hp0, hell m (by omega)] at hdimZ
  have hpZ : (p : ℤ) + 1 = m := by exact_mod_cast hp
  have hpDim := congrArg (fun z : ℤ => z * (d : ℤ)) hpZ
  simp only [add_mul, one_mul] at hpDim
  have hrank :
      (Module.finrank K ↥(V m ⊔ (V m).map φ.toLinearMap) : ℤ) =
        (ell ((m + 1) • D) : ℤ) := by
    rw [hell (m + 1) (by omega)]
    push_cast
    linarith
  change V (m + 1) ≤ V m ⊔ (V m).map φ.toLinearMap
  exact (Submodule.eq_of_le_of_finrank_eq hsub (Int.ofNat.inj hrank)).ge
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.LSpaceNsmulSuccPoleDivisorLeSup
end ProofImplementation
