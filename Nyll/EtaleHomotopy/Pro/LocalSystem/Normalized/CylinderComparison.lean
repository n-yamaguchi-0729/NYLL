/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderSolution
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePull
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Realization
public import Nyll.EtaleHomotopy.Pro.Homotopy.Equality

/-!
# Cylinder comparison for normalized primitives

Two primitives differ by a coboundary exactly when they occur at the
two ends of a primitive on the simplicial cylinder. In degrees at least
two the same criterion fixes any chosen basepoint throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open HomologicalComplex AlgebraicTopology
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

private theorem pullCohomology_cancel {Y : SSet.{u}} (p : Y ⟶ X)
    (hp : simplicialWeakEquivalences p) (n : ℕ)
    (a b : (L.pullback p).cosimplicial ⟶ L.cosimplicial)
    (ha : L.pull p ≫ a = 𝟙 _) (hb : L.pull p ≫ b = 𝟙 _) :
    homologyMap ((alternatingCofaceMapComplex _).map a) n =
      homologyMap ((alternatingCofaceMapComplex _).map b) n := by
  have := isIso_pullCohomology_of_weakEquivalence n _ hp L
  apply (cancel_epi (L.pullCohomology n p)).mp
  unfold pullCohomology pullCochains
  erw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp, ha, hb]

/-- Both sections of the cylinder projection induce the same map on local cohomology. -/
theorem normalizedClass_cylinder_endpoints
    (w : (L.pullback (fst X Δ[1])).normalizedCocycles n) :
    L.normalizedClass n (normalizedCocycleMap (M := L)
      ((L.pullback (fst X Δ[1])).pull SSet.ι₀) n w) =
    L.normalizedClass n (normalizedCocycleMap (M := L)
      ((L.pullback (fst X Δ[1])).pull SSet.ι₁) n w) := by
  let p := fst X Δ[1]
  let M := L.pullback p
  let a : M.cosimplicial ⟶ L.cosimplicial := M.pull SSet.ι₀
  let b : M.cosimplicial ⟶ L.cosimplicial := M.pull SSet.ι₁
  have ha : L.pull p ≫ a = 𝟙 _ :=
    (L.pull_pullAlong SSet.ι₀ (SSet.ι₀_fst X)).trans L.pull_id
  have hb : L.pull p ≫ b = 𝟙 _ :=
    (L.pull_pullAlong SSet.ι₁ (SSet.ι₁_fst X)).trans L.pull_id
  have t := pullCohomology_cancel L p (simplicialWeakEquivalence_cylinder X) n a b ha hb
  exact (normalizedClass_naturality a w).symm.trans
    ((ConcreteCategory.congr_hom t (M.normalizedClass n w)).trans (normalizedClass_naturality b w))

variable (z : L.normalizedCocycles (n + 1)) (u v : L.normalizedCochains.X n)
  (hu : L.normalizedCochains.d n (n + 1) u = z.val)
  (hv : L.normalizedCochains.d n (n + 1) v = z.val)

/-- Cylinder criterion for equality of primitive classes. -/
theorem normalizedSolutionOf_eq_iff_cylinder :
    L.normalizedSolutionOf z u hu = L.normalizedSolutionOf z v hv ↔
      ∃ H : (L.pullback (fst X Δ[1])).normalizedCochains.X n,
        (L.pullback (fst X Δ[1])).normalizedCochains.d n (n + 1) H =
          (L.restrictNormalized (fst X Δ[1])).f (n + 1) z.val ∧
        ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n H = u ∧
        ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n H = v := by
  refine ⟨L.exists_cylinder_of_normalizedSolutionOf_eq z u v hu hv, ?_⟩
  rintro ⟨H, hH, h₀, h₁⟩
  let p := fst X Δ[1]
  let M := L.pullback p
  let K : M.normalizedCocycles n := ⟨H - (L.restrictNormalized p).f n v, by
    change M.normalizedCochains.d n (n + 1) (H - (L.restrictNormalized p).f n v) = 0
    rw [map_sub, hH, sub_eq_zero]
    exact (congrArg ((L.restrictNormalized p).f (n + 1)) hv.symm).trans
      (L.restrictNormalized_d p (n + 1) v)⟩
  have e := L.normalizedClass_cylinder_endpoints K
  obtain ⟨w, hw⟩ := (L.normalizedClass_eq_iff _ _).mp e
  refine (L.normalizedSolutionOf_eq_iff z u v hu hv).mpr ⟨w, hw.trans ?_⟩
  let a : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₀
  let b : M.normalizedCochains ⟶ L.normalizedCochains := M.restrictNormalized SSet.ι₁
  change a.f n (H - (L.restrictNormalized p).f n v) -
    b.f n (H - (L.restrictNormalized p).f n v) = u - v
  erw [map_sub, map_sub, h₀, h₁, L.restrictNormalized_fst₀, L.restrictNormalized_fst₁,
    sub_sub_sub_cancel_right]

/-- The same cylinder can be required to be trivial on the interval over any vertex. -/
theorem normalizedSolutionOf_eq_iff_pointedCylinder (hn : 2 ≤ n) (x : X _⦋0⦌) :
    L.normalizedSolutionOf z u hu = L.normalizedSolutionOf z v hv ↔
      ∃ H : (L.pullback (fst X Δ[1])).normalizedCochains.X n,
        (L.pullback (fst X Δ[1])).normalizedCochains.d n (n + 1) H =
          (L.restrictNormalized (fst X Δ[1])).f (n + 1) z.val ∧
        ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₀).f n H = u ∧
        ((L.pullback (fst X Δ[1])).restrictNormalized SSet.ι₁).f n H = v ∧
        ((L.pullback (fst X Δ[1])).restrictNormalized
          (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]))).f n H = 0 := by
  rw [L.normalizedSolutionOf_eq_iff_cylinder z u v hu hv]
  constructor
  · rintro ⟨H, h, h₀, h₁⟩
    exact ⟨H, h, h₀, h₁, (L.pullback _).restrictNormalized_edge _ hn H⟩
  · rintro ⟨H, h, h₀, h₁, _⟩
    exact ⟨H, h, h₀, h₁⟩

end EtaleHomotopy.LocalSystem
