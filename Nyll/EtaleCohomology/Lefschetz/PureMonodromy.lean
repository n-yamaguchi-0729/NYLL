/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.CurveDual
public import Nyll.EtaleCohomology.Lefschetz.InvariantSplitting
public import Nyll.EtaleCohomology.Lefschetz.MonodromyRange

/-!
# Geometric semisimplicity on an open subset of the affine line

For an arithmetic subspace D of a pure representation V the Frobenius
eigenvalues on Hom(D,V) and End(D) have norm one. The fixed-vector
test on the former, and its dual version on the latter, split D after
restriction to the geometric subgroup. Normality then gives a splitting
for arbitrary geometric subrepresentations.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
open Stacks.EtaleCohomology Representation

namespace EtaleCohomology.Lefschetz

variable (B : BigEtaleSite.{u}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X.obj]
    [ConnectedSpace X.obj] {k : Type u} [Field k] [Finite k] (f : X.obj ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] [SmoothOfRelativeDimension 1 f]
    [IsAffine X.obj] (e : X.obj ⟶ Spec (.of (Polynomial k))) [IsOpenImmersion e]
    (he : e ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) = f)
    (kbar : Type u) [Field kbar] [Algebra k kbar] [IsAlgClosure k kbar]
    [ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k kbar))))]
    (hℓ : IsUnit (ℓ : k)) (x : GeometricPoint X.obj)
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (EtaleFundamentalGroup X.obj x) V)

include he kbar hℓ

/-- Semisimplicity of the geometric action associated with a continuous
pointwise pure arithmetic representation. The base-point comparison is
allowed to have a kernel. -/
theorem isSemisimple_geometric_of_pure_curve
    (hρ : ContinuousCoefficients ρ)
    (hp : ∀ (ι : ℚ_[ℓ] →+* ℂ) (y : closedPoints X.obj), ∃ c : ℝ, 0 < c ∧
      ∀ z : ℂ, ((ρ (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z → ‖z‖ = c)
    {Γ W : Type*} [Group Γ] [AddCommGroup W] [Module ℚ_[ℓ] W]
    (i : Γ →* EtaleFundamentalGroup X.obj x)
    (hi : i.range = (etaleFundamentalGroupMap f x).toMonoidHom.ker)
    (σ : Representation ℚ_[ℓ] Γ W) (l : W ≃ₗ[ℚ_[ℓ]] V)
    (hl : ∀ g w, l (σ g w) = ρ (i g) (l w)) :
    IsSemisimpleRepresentation σ := by
  let S := (etaleFundamentalGroupMap f x).toMonoidHom.ker
  refine isSemisimple_of_intertwining_range ρ S i hi σ l hl ?_
  apply isSemisimple_restrict_normal_of_split ρ S
  intro W hW
  let D := W.toSubmodule
  have hd (g) : D ≤ D.comap (ρ g) := fun v hv => hW g v hv
  let τ := ρ.subrepresentation D hd
  let T := linHom τ ρ
  let U := linHom τ τ
  have hτ : ContinuousCoefficients τ := hρ.subrepresentation D hd
  have hT : ContinuousCoefficients T := hρ.linHom hτ
  have hU : ContinuousCoefficients U := hτ.linHom hτ
  let j : IntertwiningMap τ ρ := { toLinearMap := D.subtype, isIntertwining' _ := rfl }
  let a := endomorphismsToHom j
  have ha : Function.Injective a.toLinearMap := by
    intro v w h
    exact LinearMap.ext fun t => Subtype.ext (LinearMap.congr_fun h t)
  have ht (ι : ℚ_[ℓ] →+* ℂ) (y : closedPoints X.obj) :
      ∀ z : ℂ, ((T (geometricFrobeniusFamily f x y)).charpoly.map ι).IsRoot z → ‖z‖ = 1 := by
    obtain ⟨_, hc, hy⟩ := hp ι y
    exact norm_eq_one_linHom_subrepresentation ι ρ D hd _ hc hy
  refine isComplemented_of_fixed_tests (ρ.comp S.subtype) W ?_ ?_
  · refine disjoint_dual_invariants_of_pure_curve B X ℓ f e he kbar hℓ x U hU ?_
      S.subtype S.range_subtype (U.comp S.subtype) (LinearEquiv.refl _ _) (fun _ _ => rfl)
    intro ι y
    refine ⟨1, one_pos, ?_⟩
    intro z hz
    exact ht ι y z (isRoot_charpoly_map_of_injective ι (j := a.toLinearMap)
      (IntertwiningMap.isIntertwining U T a _) ha hz)
  · exact disjoint_invariants_of_pure_curve B X ℓ f e he kbar hℓ x T hT
      (fun ι y => ⟨1, one_pos, ht ι y⟩)

end EtaleCohomology.Lefschetz
