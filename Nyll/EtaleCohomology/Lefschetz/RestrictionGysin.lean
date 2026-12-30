/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Restriction and Gysin under Poincaré duality

Perfect pairings transfer the isomorphism in weak Lefschetz to the Gysin map.
In the middle degree, Deligne, *La conjecture de Weil II*, Lemma 4.1.2, uses a
restriction of the intersection form. For a smooth hyperplane section `Y` of an
`n`-dimensional variety `X`, the three spaces in this criterion are
`Hⁿ⁻¹(X)`, `Hⁿ⁻¹(Y)` and `Hⁿ⁺¹(X)(1)`. The two trace pairings take values in the same
Tate line, identified here with the coefficient field.
-/

public section

namespace EtaleCohomology.Lefschetz

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Under perfect pairings the Gysin map corresponds to the dual of restriction.
In particular, an isomorphism in either direction gives one in the other. -/
theorem bijective_gysin_iff_bijective_restriction {Z : Type*} [AddCommGroup Z] [Module K Z]
    (r : U →ₗ[K] V) (g : Z →ₗ[K] W) (P : W →ₗ[K] U →ₗ[K] K) [P.IsPerfPair]
    (Q : Z →ₗ[K] V →ₗ[K] K) [Q.IsPerfPair] (hadj : ∀ y x, P (g y) x = Q y (r x)) :
    Function.Bijective g ↔ Function.Bijective r := by
  have h : P ∘ g = r.dualMap ∘ Q := by
    funext y
    exact LinearMap.ext (hadj y)
  rw [← Function.Bijective.of_comp_iff' (LinearMap.IsPerfPair.bijective_left P) g, h,
    Function.Bijective.of_comp_iff r.dualMap (LinearMap.IsPerfPair.bijective_left Q),
    LinearMap.dualMap_bijective_iff]

/-- At the boundary of weak Lefschetz only injectivity is available.
Its dual is precisely surjectivity of Gysin. -/
theorem surjective_gysin_iff_injective_restriction {Z : Type*} [AddCommGroup Z] [Module K Z]
    (r : U →ₗ[K] V) (g : Z →ₗ[K] W) (P : W →ₗ[K] U →ₗ[K] K) [P.IsPerfPair]
    (Q : Z →ₗ[K] V →ₗ[K] K) [Q.IsPerfPair] (hadj : ∀ y x, P (g y) x = Q y (r x)) :
    Function.Surjective g ↔ Function.Injective r := by
  have h : P ∘ g = r.dualMap ∘ Q := by
    funext y
    exact LinearMap.ext (hadj y)
  rw [← Function.Surjective.of_comp_iff' (LinearMap.IsPerfPair.bijective_left P) g, h,
    Function.Surjective.of_comp_iff r.dualMap (LinearMap.IsPerfPair.bijective_left Q).2,
    LinearMap.dualMap_surjective_iff]

variable [FiniteDimensional K U]

/-- For injective restriction `r` and its Gysin adjoint `g`, the composite is bijective
exactly when the intersection form is nondegenerate on the image of restriction.
The perfect pairing `P` identifies the target with the dual of the source. -/
theorem bijective_gysin_comp_restriction_iff
    (r : U →ₗ[K] V) (g : V →ₗ[K] W) (P : W →ₗ[K] U →ₗ[K] K) [P.IsPerfPair]
    (B : LinearMap.BilinForm K V) (hr : Function.Injective r)
    (hadj : ∀ y x, P (g y) x = B y (r x)) :
    Function.Bijective (g.comp r) ↔ (B.restrict (LinearMap.range r)).Nondegenerate := by
  let e := LinearEquiv.ofInjective r hr
  let D := LinearMap.BilinForm.congr e.symm (B.restrict (LinearMap.range r))
  have hD : ⇑D = P ∘ (g.comp r) := by
    funext x
    exact LinearMap.ext fun y => (hadj (r x) y).symm
  rw [← LinearMap.BilinForm.nondegenerate_congr_iff e.symm]
  change Function.Bijective (g.comp r) ↔ D.Nondegenerate
  rw [← Function.Bijective.of_comp_iff' (LinearMap.IsPerfPair.bijective_left P) (g.comp r), ← hD]
  exact ⟨fun h => (LinearMap.IsPerfPair.of_bijective D h).nondegenerate,
    fun h => (D.toDual h).bijective⟩

end EtaleCohomology.Lefschetz
